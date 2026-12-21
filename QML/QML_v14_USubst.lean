import QML.QML_v14_Completeness
import QML.QML_v14_Full

/-!
# QML v14 — uniform substitution, semantically

`docs/v12-metatheory-todo.md` §9 item 2, for V14.  Every relation symbol `R` is replaced, at once,
by a formula `ψ R` with one hole, the tuple of `R`'s arguments: `ψ R` is written at the root
context (`Ctx.root`) with one bound slot of type `Ty.tup n` (`n` base objects), so it uses only the
atom's own arguments (the restriction is forced: a term reads only objects held at its focus, and
V14 has no objects common to every world).  Inside, `ψ R` may use every former.

* **Placing `ψ R` at an atom** (`USubst.place`): a substitution renames its slot to the target's
  next bound name (`Ctx.hole`, the root with one slot of a chosen name; bound names are numbered
  per tree, and moves keep them); a move carries it to the focus (`· ++ focus`); instantiation
  fills the slot with the tuple of the atom's arguments.
* **The substitution** (`WFF.usubst`): `R(t₁, …, tₙ)` becomes `ψ R` placed at `(t₁, …, tₙ)`; every
  other former is kept.
* **Semantics** (`USubst.sat_usubst`): the model that reads `R` as `ψ R` (`Model.uswap`) satisfies a
  formula just when the original satisfies its substitution.  It has the original's frame, values
  and contents, so it is closed and onto whenever the original is: every flag combination.
* ⭐`Derives.usubst`, ⭐`Proof.usubst`: **derivability is closed under uniform substitution**, by
  soundness and strong completeness.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Tuples of base objects -/

/-- `base × (base × ⋯ × 𝟙)`, `n` times: the type of `n` arguments. -/
def Ty.tup : ℕ → Ty
  | 0 => .unit
  | n + 1 => .prod .base (Ty.tup n)

theorem Ty.wfTy_tup (L : Tree) (p : Pos) : ∀ n, L.WfTy p (Ty.tup n)
  | 0 => .unit
  | n + 1 => .prod .base (Ty.wfTy_tup L p n)

theorem Ty.move_tup (ρ : Pos → Pos) (ν : Root → Name) : ∀ n, (Ty.tup n).move ρ ν = Ty.tup n
  | 0 => rfl
  | n + 1 => by rw [Ty.tup, Ty.move, Ty.move, Ty.move_tup ρ ν n]

/-! ## The hole's context -/

/-- ⭐**The root with one bound slot**, named `d`, of the tuple type. -/
def Ctx.hole (n d : ℕ) : Ctx where
  toView := Ctx.root.toView.bind d (fun _ ℓ h s hs => by
    rw [(Tree.at_root h).2] at hs
    cases hs) (Ty.tup n) (Ty.wfTy_tup _ _ n)
  thawed := Ctx.root.thawed.modify (f := Layer.bindF d (Ty.tup n)) (fun _ => rfl) ([] : Pos)

/-- `ψ`'s context: the root with its slot. -/
abbrev Ctx.holeRoot (n : ℕ) : Ctx := Ctx.root.bind (Ty.tup n) (Ty.wfTy_tup _ _ n)

theorem Ctx.hole_sd (n d : ℕ) : (Ctx.hole n d).sd = d + 1 := by
  change max (d + 1) 0 = d + 1
  exact Nat.max_eq_left (Nat.zero_le _)

theorem Ctx.root_le_hole (n d : ℕ) : Ctx.root.tree.Le (Ctx.hole n d).tree := by
  change Tree.root.Le (Tree.root.modify (Layer.bindF d (Ty.tup n)) [])
  exact Tree.le_modify fun ℓ hℓ => Layer.le_bindF (fun s hs => by
    rw [(Tree.at_root hℓ).2] at hs
    cases hs) _

/-! ## Placing `ψ` at an atom -/

namespace USubst

/-- The renaming of `ψ`'s slot to `d`. -/
abbrev ren (d : ℕ) : Subst σ := Subst.inst Ctx.root (.ren (.root ⟨[], .bnd d⟩))

theorem ren_onC (n d : ℕ) : (ren (σ := σ) d).OnC (Ctx.holeRoot n) (Ctx.hole n d) :=
  Subst.OnC.inst (Ctx.root_le_hole n d) rfl rfl
    ⟨rfl, Tree.entry_bind_self Ctx.root.here d (Ty.tup n)⟩

/-- The root's empty layer into any context's focus. -/
theorem root_moves (Γ : Ctx) :
    Tree.Moves (· ++ Γ.focus) Ctx.root.tree Γ.tree (fun r => r.name) := by
  refine ⟨fun q ℓ hq => ?_, fun q b hq hb => ?_, fun _ _ => rfl⟩
  · obtain ⟨rfl, rfl⟩ := Tree.at_root hq
    obtain ⟨ℓ', hℓ', hf⟩ := Γ.thawed _ Γ.here
    refine ⟨ℓ', hℓ', ⟨fun n T h => by simp at h, fun d T h => by simp at h,
      fun y hy => by simp at hy, fun _ => hf⟩⟩
  · obtain ⟨ℓ, hℓ⟩ := hb
    exact absurd (Tree.at_root hℓ).1 (List.cons_ne_nil _ _)

/-- ⭐**The hole's context into a binder at any focus**, its slot to the binder's. -/
theorem hole_moves (n : ℕ) (Γ : Ctx) (hT : Γ.toView.WfTy (Ty.tup n)) :
    (Ctx.hole n Γ.sd).Moves (· ++ Γ.focus) (Γ.bind (Ty.tup n) hT) (fun r => r.name) := by
  refine ⟨⟨rfl, ?_⟩, by rw [Ctx.hole_sd, Ctx.sd_bind]⟩
  have h := (root_moves Γ).modify [] (f := Layer.bindF Γ.sd (Ty.tup n))
    (f' := Layer.bindF Γ.sd (Ty.tup n)) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · exact h
  · intro ℓ ℓ' _ hm
    refine ⟨hm.entries, fun d T h => ?_, hm.opened, hm.frozen⟩
    simp only [Layer.bindF, List.lookup_cons] at h ⊢
    split at h
    · cases h
      rw [Ty.move_tup]
    · exact hm.slots d T h
  · intro q ℓ ℓ' hq hm
    refine ⟨hm.entries, fun d T h => ?_, hm.opened, hm.frozen⟩
    obtain ⟨-, rfl⟩ := Tree.at_root hq
    simp at h

end USubst

/-! ## The substitution -/

variable (ψ : (r : σ.RelSyms) → WFF σ (Ctx.holeRoot (σ.relArity r)))

namespace USubst

/-- ⭐**`ψ r` placed at a tuple of arguments** `s` at the focus: its slot renamed to the focus's next
    bound name, moved to the focus, and instantiated at `s`. -/
def place {Γ : Ctx} (r : σ.RelSyms) (s : Term σ Γ.toView (Ty.tup (σ.relArity r))) : WFF σ Γ :=
  WFF.inst (hT := Ty.wfTy_tup _ _ _)
    (((ψ r).subst (ren_onC _ Γ.sd)).move (hole_moves _ Γ (Ty.wfTy_tup _ _ _))) s

end USubst

/-- An atom's substitute, given the tuple of the arguments supplied outside the relation. -/
def Rel.usub : {Γ : Ctx} → {k : ℕ} → Rel σ Γ.toView k → Term σ Γ.toView (Ty.tup k) → WFF σ Γ
  | _, _, .R r, s => USubst.place ψ r.1 (cast (by rw [r.2]) s)
  | _, _, .eval ρ t, s => Rel.usub ρ (.pair t s)

/-- ⭐**Uniform substitution**: every atom `R(t̄)` replaced by `ψ R` placed at `t̄`. -/
def WFF.usubst : {Γ : Ctx} → WFF σ Γ → WFF σ Γ
  | _, .atom ρ => Rel.usub ψ ρ .unit
  | _, .eq s t => .eq s t
  | _, .top => .top
  | _, .bot => .bot
  | _, .and φ χ => .and (WFF.usubst φ) (WFF.usubst χ)
  | _, .or φ χ => .or (WFF.usubst φ) (WFF.usubst χ)
  | _, .imp φ χ => .imp (WFF.usubst φ) (WFF.usubst χ)
  | _, .all T hT φ => .all T hT (WFF.usubst φ)
  | _, .ex T hT φ => .ex T hT (WFF.usubst φ)
  | _, .nu m hm φ => .nu m hm (WFF.usubst φ)
  | _, .goto t ha φ => .goto t ha (WFF.usubst φ)
  | _, .opn y hy φ => .opn y hy (WFF.usubst φ)

/-- A hypothesis, substituted, at its place. -/
def HypAt.usubst {Γ : Ctx} (x : HypAt σ Γ) : HypAt σ Γ := ⟨x.pos, x.has, WFF.usubst ψ x.fml⟩

/-! ## A model with its symbols read anew -/

universe u

/-- ⭐**`M` with its symbols read anew**: the frame, values and contents kept.  The models of
    uniform substitution (`Model.uswap`) and of generalisation on constants (`Model.setF`). -/
def Model.reread (M : Model.{u} σ)
    (rel : (r : σ.RelSyms) → (w : M.frame.W) → (Fin (σ.relArity r) → M.frame.D w) → Prop)
    (func : (f : σ.FuncSyms) → (w : M.frame.W) → (Fin (σ.funcArity f) → M.frame.D w) →
      M.frame.D w) : Model.{u} σ :=
  { M with relInterp := rel, funcInterp := func }

/-- An environment, in the model reading its symbols anew. -/
def Env.reread {M : Model.{u} σ} (η : Env M) (rel func) : Env (M.reread rel func) :=
  ⟨η.world, η.root⟩

section Reread

variable {M : Model.{u} σ}
  {rel : (r : σ.RelSyms) → (w : M.frame.W) → (Fin (σ.relArity r) → M.frame.D w) → Prop}
  {func : (f : σ.FuncSyms) → (w : M.frame.W) → (Fin (σ.funcArity f) → M.frame.D w) →
    M.frame.D w}

theorem Env.wsem_reread (η : Env M) (ρ : ℕ → M.frame.W) :
    (η.reread rel func).wsem ρ = η.wsem ρ := by
  funext x
  cases x <;> rfl

theorem Env.semTy_reread (η : Env M) (T : Ty) (ρ : ℕ → M.frame.W) :
    (η.reread rel func).semTy ρ T = η.semTy ρ T :=
  congrArg (SemTy.ofTy · T) (η.wsem_reread ρ)

theorem Model.fstObj_reread (o : M.frame.Obj) : (M.reread rel func).fstObj o = M.fstObj o := by
  obtain ⟨w, S, x⟩ := o
  cases S <;> rfl

theorem Model.sndObj_reread (o : M.frame.Obj) : (M.reread rel func).sndObj o = M.sndObj o := by
  obtain ⟨w, S, x⟩ := o
  cases S <;> rfl

theorem Model.atObj_reread (o : M.frame.Obj) : (M.reread rel func).atObj o = M.atObj o := by
  obtain ⟨w, S, x⟩ := o
  cases S <;> rfl

theorem Model.appObj_reread (o : M.frame.Obj) (v : M.frame.W) :
    (M.reread rel func).appObj o v = M.appObj o v := by
  obtain ⟨w, S, x⟩ := o
  cases S <;> rfl

theorem Model.diaObj_reread (o : M.frame.Obj) (v : M.frame.W) :
    (M.reread rel func).diaObj o v = M.diaObj o v := by
  obtain ⟨w, S, x⟩ := o
  cases S <;> rfl

theorem Model.stepObj_reread (ws : Pos → M.frame.W) (o : M.frame.Obj) (s : Step) :
    (M.reread rel func).stepObj ws o s = M.stepObj ws o s := by
  obtain ⟨w, S, x⟩ := o
  cases S <;> cases s <;> rfl

theorem Env.get_reread (η : Env M) : ∀ v : Addr, (η.reread rel func).get v = η.get v
  | .root _ => rfl
  | .step v s => by
      simp only [Env.get, Env.get_reread η v, Model.stepObj_reread]
      rfl

theorem Env.push_reread (η : Env M) (c : Pos) (v : M.frame.W) :
    (η.reread rel func).push c v = (η.push c v).reread rel func := rfl

theorem Env.set_reread (η : Env M) (r : Root) (o : M.frame.Obj) :
    (η.reread rel func).set r o = (η.set r o).reread rel func := rfl

theorem Env.Fits.reread {η : Env M} {L : Tree} (h : η.Fits L) :
    (η.reread rel func).Fits L := by
  refine ⟨h.up, fun r T hr => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := h.decl r T hr
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq rfl (η.semTy_reread T _).symm x
    exact ⟨x', hx.trans (congrArg some hx')⟩
  · change ((η.reread rel func).get y).isSome
    rw [Env.get_reread]
    exact h.opened y hy

theorem Env.Fits.of_reread {η : Env M} {L : Tree} (h : (η.reread rel func).Fits L) :
    η.Fits L := by
  refine ⟨h.up, fun r T hr => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := h.decl r T hr
    obtain ⟨x', hx'⟩ := Frame.Obj.eq_of_eq rfl (η.semTy_reread T _) x
    exact ⟨x', hx.trans (congrArg some hx')⟩
  · have := h.opened y hy
    change ((η.reread rel func).get y).isSome at this
    rwa [Env.get_reread] at this

theorem Model.Laws.reread (hO : M.Laws) : (M.reread rel func).Laws :=
  ⟨hO.box, hO.dia, hO.liftB, hO.liftD, hO.liftBE, hO.liftDE, hO.boxD, hO.diaD, hO.injBoxD,
    hO.injDiaD⟩

end Reread

/-! ## The model that reads each relation as its substitute -/

namespace USubst

/-- The tuple type's meaning. -/
def semTup {W : Type u} : ℕ → SemTy W
  | 0 => .unit
  | n + 1 => .prod .base (semTup n)

theorem semTy_tup {M : Model.{u} σ} (η : Env M) (ρ : ℕ → M.frame.W) :
    ∀ n, η.semTy ρ (Ty.tup n) = semTup n
  | 0 => rfl
  | n + 1 => congrArg (SemTy.prod .base) (semTy_tup η ρ n)

/-- `n` arguments as one tuple. -/
def tupVal {F : Frame.{u} σ} {w : F.W} : ∀ n, (Fin n → F.D w) → F.Dom w (semTup n)
  | 0, _ => PUnit.unit
  | n + 1, a => ((a 0 : F.D w), tupVal n (Fin.tail a))

/-- `n` arguments as one tuple object. -/
def tupObj {F : Frame.{u} σ} (w : F.W) (n : ℕ) (a : Fin n → F.D w) : F.Obj :=
  ⟨w, semTup n, tupVal n a⟩

/-- `ψ`'s environment: every position at `w`, the slot holding `o`. -/
def holeEnv (M : Model.{u} σ) (w : M.frame.W) (o : M.frame.Obj) : Env M :=
  ⟨fun _ => w, fun r => if r = ⟨[], .bnd 0⟩ then some o else none⟩

end USubst

/-- ⭐**The model reading each relation symbol `R` as `ψ R`**, at the arguments' tuple; otherwise
    the original. -/
noncomputable abbrev Model.uswap (M : Model.{u} σ) : Model.{u} σ :=
  M.reread (fun r w a => sat (USubst.holeEnv M w (USubst.tupObj w _ a)) (ψ r)) M.funcInterp

/-- An environment, in the swapped model. -/
abbrev Env.toU {M : Model.{u} σ} (η : Env M) : Env (M.uswap ψ) := η.reread _ _

namespace USubst

variable {ψ} {M : Model.{u} σ}

mutual
  theorem func_toU : ∀ {V : View} {n : ℕ} (g : Func σ V n) (η : Env M),
      Func.interp (η.toU ψ) g = Func.interp η g
    | _, _, .F _, _ => rfl
    | _, _, .eval g t, η => by
        simp only [Func.interp, func_toU g η, interp_toU t η]
        rfl

  theorem interp_toU : ∀ {V : View} {T : Ty} (t : Term σ V T) (η : Env M),
      Term.interp (η.toU ψ) t = Term.interp η t
    | _, _, .var v _, η => Env.get_reread η v
    | _, _, .func f, η => by
        simp only [Term.interp, func_toU f η]
        rfl
    | _, _, .unit, _ => rfl
    | _, _, .pair s t, η => by
        simp only [Term.interp, interp_toU s η, interp_toU t η]
        rfl
    | _, _, .nutm t, η => by
        simp only [Term.interp]
        change M.nuVal _ _ _ = M.nuVal _ _ _
        congr 1
        · funext v
          exact interp_toU t (η.push _ v)
    | _, _, .atm _ _ u, η => by
        simp only [Term.interp, interp_toU u η]
        rfl
    | _, _, .diatm _ _ _ u, η => by
        simp only [Term.interp]
        change M.diaVal _ _ _ _ = M.diaVal _ _ _ _
        congr 1
        · funext v
          rw [Env.push_reread, Env.get_reread]
        · funext v
          exact interp_toU u (η.push _ v)
end

/-! ### The swapped model's conditions -/

theorem eval_uswap : ∀ (P : Comb σ) (ws : WRef → M.frame.W) (o : M.frame.Obj),
    Comb.eval (M.uswap ψ) P ws o = Comb.eval M P ws o := by
  intro P
  induction P with
  | id => intros; rfl
  | comp g h ihg ihh => intro ws o; simp only [Comb.eval, ihg, ihh]
  | fst => intros; exact Model.fstObj_reread _
  | snd => intros; exact Model.sndObj_reread _
  | pair g h ihg ihh => intro ws o; simp only [Comb.eval, ihg, ihh]; rfl
  | unit => intros; rfl
  | func f gs ih =>
      intro ws o
      classical
      let G : (Fin (σ.funcArity f) → Option M.frame.Obj) → Option M.frame.Obj := fun v =>
        if h : ∀ i, ∃ d, (v i).bind (Frame.Obj.as o.1 .base) = some d then
          some ⟨o.1, .base, M.funcInterp f o.1 fun i => (h i).choose⟩
        else none
      change G (fun i => Comb.eval (M.uswap ψ) (gs i) ws o) = G (fun i => Comb.eval M (gs i) ws o)
      congr 1
      funext i
      exact ih i ws o
  | app u => intros; exact Model.appObj_reread _ _
  | atOut u => intros; exact Model.atObj_reread _
  | atIn u => intros; rfl
  | atRe u => intro ws o; obtain ⟨w, S, x⟩ := o; cases S <;> rfl
  | atJoin =>
      intro ws o
      obtain ⟨w, S, x⟩ := o
      cases S with
      | «at» v S' => cases S' <;> rfl
      | _ => rfl
  | atMap u g ih => intro ws o; simp only [Comb.eval, ih, Model.atObj_reread]; rfl
  | atPair u =>
      intro ws o
      simp only [Comb.eval, Model.fstObj_reread, Model.sndObj_reread, Model.atObj_reread]
      rfl
  | atUnit u => intros; rfl
  | nuLam c B g ih => intro ws o; simp only [Comb.eval, ih]; rfl
  | diaLam x c B g ih =>
      intro ws o
      simp only [Comb.eval, ih, Model.fstObj_reread, Model.sndObj_reread, Model.diaObj_reread]
      rfl

theorem closed_uswap (hM : M.Closed) : (M.uswap ψ).Closed := by
  intro P A B L x ws hP hO hR d
  obtain ⟨e, he⟩ := hM P A B L x ws hP hO hR d
  refine ⟨e, ?_⟩
  rw [eval_uswap]
  exact he

/-! ### Placing, semantically -/

theorem holeRoot_has {n : ℕ} {q : Pos} (h : (Ctx.holeRoot n).tree.Has q) : q = [] := by
  obtain ⟨ℓ, hℓ⟩ :=
    (Tree.sk_modify (Layer.bindF 0 (Ty.tup n)) (fun _ => rfl) Tree.root []).2.has q h
  exact (Tree.at_root hℓ).1

theorem holeRoot_hasRoot {n : ℕ} {r : Root} (h : (Ctx.holeRoot n).tree.HasRoot r) :
    r = ⟨[], .bnd 0⟩ := by
  obtain ⟨T, hT⟩ := h
  rcases Tree.entry_bindF hT with ⟨rfl, -⟩ | hT
  · rfl
  · rw [show Ctx.root.tree = Tree.root from rfl, Tree.entry_root] at hT
    cases hT

variable (ψ) in
/-- ⭐**`ψ r` placed at `s` holds just when `ψ r` holds of `s`'s value**, at the focus's world. -/
theorem sat_place (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) (r : σ.RelSyms)
    (s : Term σ Γ.toView (Ty.tup (σ.relArity r))) {o : M.frame.Obj}
    (hs : Term.interp η s = some o) :
    sat η (place ψ r s) ↔ sat (holeEnv M (η.world Γ.focus) o) (ψ r) := by
  obtain ⟨x, rfl⟩ := Term.interp_typed s hη hs
  have hT : Γ.toView.WfTy (Ty.tup (σ.relArity r)) := Ty.wfTy_tup _ _ _
  have h₂ : (η.set ⟨Γ.focus, .bnd Γ.sd⟩ ⟨_, _, x⟩).Fits (Γ.bind _ hT).tree := hη.set _ hT x
  have hm := hole_moves (σ.relArity r) Γ hT
  have h₁ := h₂.pull (Ctx.hole _ Γ.sd).good hm.view.tree
  unfold place
  rw [sat_inst hM hη _ s hs, sat_move hm _ (Env.along_pull _ _ _ _ _), sat_subst hM _ _ h₁]
  refine sat_agree (ψ r) ⟨fun q hq => ?_, fun r' hr => ?_⟩
  · rw [holeRoot_has hq]
    rfl
  · rw [holeRoot_hasRoot hr]
    change (η.set ⟨Γ.focus, .bnd Γ.sd⟩ _).root ⟨[] ++ Γ.focus, .bnd Γ.sd⟩ =
      if (⟨[], .bnd 0⟩ : Root) = ⟨[], .bnd 0⟩ then some _ else none
    rw [List.nil_append, if_pos rfl]
    exact if_pos rfl

/-! ### Atoms -/

theorem rel_world {M : Model.{u} σ} {η : Env M} : ∀ {V : View} {n : ℕ} (ρ : Rel σ V n)
    {P : M.frame.RObj n}, Rel.interp η ρ = some P → P.1 = η.world V.focus
  | _, _, .R _, _, h => by
      simp only [Rel.interp] at h
      cases h
      rfl
  | _, _, .eval ρ _, _, h => by
      simp only [Rel.interp] at h
      obtain ⟨P', hP', h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h'
      exact rel_world ρ hP'

theorem tupVal_cons {F : Frame.{u} σ} {w : F.W} (n : ℕ) (d : F.D w) (a : Fin n → F.D w) :
    tupVal (n + 1) (Fin.cons d a : Fin (n + 1) → F.D w) = ((d : F.D w), tupVal n a) := by
  simp only [tupVal, Fin.cons_zero, Fin.tail_cons]

variable (ψ) in
/-- ⭐**An atom's substitute**, given the tuple `s` of the arguments supplied outside `ρ`, holds just
    when the swapped model's relation holds of all the arguments. -/
theorem sat_usub (hM : M.Full) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) :
    ∀ {k : ℕ} (ρ : Rel σ Γ.toView k) (s : Term σ Γ.toView (Ty.tup k))
      (a : Fin k → M.frame.D (η.world Γ.focus)),
      Term.interp η s = some (tupObj _ k a) →
      ((∃ f, Rel.interp (η.toU ψ) ρ = some ⟨η.world Γ.focus, f⟩ ∧ f a) ↔
        sat η (Rel.usub ψ ρ s))
  | _, .R ⟨r, rfl⟩, s, a, hs => by
      simp only [Rel.usub, cast_eq]
      rw [sat_place ψ hM hη r s hs]
      constructor
      · rintro ⟨f, hf, hfa⟩
        simp only [Rel.interp] at hf
        have e := eq_of_heq (Sigma.mk.inj (Option.some.inj hf)).2
        subst e
        exact hfa
      · intro h
        refine ⟨fun args => (M.uswap ψ).relInterp r _ args, ?_, h⟩
        simp only [Rel.interp]
        rfl
  | k, .eval ρ t, s, a, hs => by
      obtain ⟨d, hd⟩ := Term.interp_some hM t hη
      have hd' : Term.interp η t = some ⟨_, .base, (d : M.frame.D (η.world Γ.focus))⟩ := hd
      have hps : Term.interp η (.pair t s) = some (tupObj _ (k + 1) (Fin.cons d a)) := by
        simp only [Term.interp, hd', hs, Option.bind_some, tupObj, Frame.Obj.pair,
          Frame.Obj.as_self, Option.map_some, tupVal_cons]
        rfl
      rw [show Rel.usub ψ (.eval ρ t) s = Rel.usub ψ ρ (.pair t s) by rw [Rel.usub],
        ← sat_usub hM hη ρ _ _ hps]
      simp only [Rel.interp, interp_toU]
      constructor
      · rintro ⟨f, hf, hfa⟩
        obtain ⟨P, hP, h'⟩ := Option.bind_eq_some_iff.mp hf
        obtain ⟨w', g⟩ := P
        obtain rfl : w' = η.world Γ.focus := rel_world ρ hP
        rw [hd', Option.bind_some, Frame.Obj.as_self, Option.map_some] at h'
        have e := eq_of_heq (Sigma.mk.inj (Option.some.inj h')).2
        subst e
        exact ⟨g, hP, hfa⟩
      · rintro ⟨g, hg, hga⟩
        refine ⟨fun args => g (Fin.cons d args), ?_, hga⟩
        rw [hg, Option.bind_some, hd', Option.bind_some, Frame.Obj.as_self, Option.map_some]

/-! ### The truth lemma -/

theorem forall_obj_congr {F : Frame.{u} σ} {w : F.W} {S S' : SemTy F.W} (e : S = S')
    (P : F.Obj → Prop) : (∀ x : F.Dom w S, P ⟨w, S, x⟩) ↔ ∀ x : F.Dom w S', P ⟨w, S', x⟩ := by
  subst e
  rfl

theorem exists_obj_congr {F : Frame.{u} σ} {w : F.W} {S S' : SemTy F.W} (e : S = S')
    (P : F.Obj → Prop) : (∃ x : F.Dom w S, P ⟨w, S, x⟩) ↔ ∃ x : F.Dom w S', P ⟨w, S', x⟩ := by
  subst e
  rfl

variable (ψ) in
/-- ⭐⭐**The swapped model satisfies a formula just when the original satisfies its uniform
    substitution.** -/
theorem sat_usubst (hM : M.Full) : ∀ {Γ : Ctx} (φ : WFF σ Γ) {η : Env M}, η.Fits Γ.tree →
    (sat (η.toU ψ) φ ↔ sat η (WFF.usubst ψ φ))
  | Γ, .atom ρ, η, hη => by
      have hu : Term.interp η (.unit : Term σ Γ.toView .unit) =
          some (tupObj _ 0 (Fin.elim0 : Fin 0 → M.frame.D (η.world Γ.focus))) := rfl
      rw [WFF.usubst, ← sat_usub ψ hM hη ρ .unit _ hu]
      simp only [sat]
      constructor
      · rintro ⟨⟨w, f⟩, hP, hf⟩
        obtain rfl : w = η.world Γ.focus := rel_world ρ hP
        exact ⟨f, hP, hf⟩
      · rintro ⟨f, hP, hf⟩
        exact ⟨_, hP, hf⟩
  | _, .eq s t, η, _ => by
      simp only [sat, WFF.usubst, interp_toU]
      rfl
  | _, .top, _, _ => Iff.rfl
  | _, .bot, _, _ => Iff.rfl
  | _, .and φ χ, _, hη => and_congr (sat_usubst hM φ hη) (sat_usubst hM χ hη)
  | _, .or φ χ, _, hη => or_congr (sat_usubst hM φ hη) (sat_usubst hM χ hη)
  | _, .imp φ χ, _, hη => imp_congr (sat_usubst hM φ hη) (sat_usubst hM χ hη)
  | Γ, .all T hT φ, η, hη => by
      simp only [sat, WFF.usubst]
      refine (forall_obj_congr (Env.semTy_reread η T _)
        (fun o => sat ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).toU ψ) φ)).trans
        (forall_congr' fun x => ?_)
      exact sat_usubst hM φ (hη.set T hT x)
  | Γ, .ex T hT φ, η, hη => by
      simp only [sat, WFF.usubst]
      refine (exists_obj_congr (Env.semTy_reread η T _)
        (fun o => sat ((η.set ⟨Γ.focus, .bnd Γ.sd⟩ o).toU ψ) φ)).trans
        (exists_congr fun x => ?_)
      exact sat_usubst hM φ (hη.set T hT x)
  | Γ, .nu m hm φ, η, hη => by
      simp only [sat, WFF.usubst]
      exact forall_congr' fun v => imp_congr_right fun hv =>
        sat_usubst hM φ (hη.push Γ.good hm false hv)
  | _, .goto t ha φ, η, hη => by
      simp only [sat, WFF.usubst]
      exact sat_usubst hM φ hη
  | _, .opn y hy φ, η, hη => by
      simp only [sat, WFF.usubst, Env.get_reread]
      exact and_congr_right fun hs => sat_usubst hM φ (hη.openW hs)

end USubst

/-! ## Uniform substitution -/

/-- ⭐**Consequence is closed under uniform substitution**, in every system. -/
theorem Entails.usubst {Γ : Ctx} {S : Set (HypAt σ Γ)} {φ : WFF σ Γ} (h : Entails S φ) :
    Entails (HypAt.usubst ψ '' S) (WFF.usubst ψ φ) := by
  intro M hM hO η hη hsat
  have hF := Model.Closed.full hM
  refine (USubst.sat_usubst ψ hF φ hη).mp ?_
  refine h _ (USubst.closed_uswap hM) (hO.reread) _ (Env.Fits.reread hη) fun x hx => ?_
  exact (USubst.sat_usubst ψ hF x.fml hη).mpr (hsat _ ⟨x, hx, rfl⟩)

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐⭐**Derivability from a set is closed under uniform substitution**, in every system. -/
theorem Derives.usubst {Γ : Ctx} {S : Set (HypAt σ Γ)} {φ : WFF σ Γ} (h : Derives S φ) :
    Derives (HypAt.usubst ψ '' S) (WFF.usubst ψ φ) :=
  strong_completeness (h.entails.usubst ψ)

/-- ⭐⭐**Uniform substitution, for proofs**: a proof gives one of the substituted formula from the
    substituted hypotheses, in every system. -/
theorem Proof.usubst {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ} (p : Proof σ Γ H φ) :
    Nonempty (Proof σ Γ (H.map (HypAt.usubst ψ)) (WFF.usubst ψ φ)) := by
  obtain ⟨H', hH', ⟨q⟩⟩ := Derives.usubst ψ (S := {x | x ∈ H}) ⟨H, fun _ h => h, ⟨p⟩⟩
  refine ⟨Proof.Raw.addHyps q fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨z, hz, rfl⟩ := hH' y hy
  exact List.mem_map_of_mem (List.mem_map_of_mem hz)

/-- ⭐**The theorems of every system are closed under uniform substitution.** -/
theorem Proof.usubst_thm {Γ : Ctx} {φ : WFF σ Γ} (p : Proof σ Γ [] φ) :
    Nonempty (Proof σ Γ [] (WFF.usubst ψ φ)) :=
  Proof.usubst ψ p

end V14
