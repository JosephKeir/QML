import QML.QML_v12m_RetLiftN
import QML.QML_v12m_BRetOutC

/-!
# QML v12m — strong B on S5: what the ties say in a model

The semantic half of `QML_v12m_RetLiftN` (whose derivations are in the proof library): a tie, read
in a model, makes the companion `Ind` to its contents.
-/

namespace V12M

universe u v

variable [ModalSys]

open BArrow

/-! ## What the ties say in a model -/

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-- ⭐**A tie, read**: the companion read along the way home is `Ind` to whatever its contents are.
    `Ind` need not compose, so the value is moved inside the `Back` atom first (`hM.inv`), and the
    own arrow reads the atom (`RoundTrip.own`). -/
theorem ind_of_tie (hS : ModalSys.BStrong = true) (hT : ModalSys.T = true)
    (hF : ModalSys.Four = true) (hM : M.IndInvariant) {Ω : Ctx} {d : ℕ}
    (hs : Ω.SlotsFrom d) {v w : M.frame.W} (env : M.Env Ω v) {C : VarType} {Y z : VarSymb}
    (hY : Ω.ref Y = some (.VTypeBox C)) (hz : Ω.boxIn.ref z = some C)
    (hsat : M.sat env (WFF.box (WFF.holeAt hs.boxIn
      (Term.pair (Term.eta z C hz) (Term.eta (.step Y .keep) (.VTypeBox C)
        (Ctx.ref_keep_of' hF hY rfl))) (WFF.backDup hS hF C))))
    (r : M.frame.R v w) (o : M.frame.Dom C w)
    (hi : M.Ind ((env.boxPush ⟨w, ⟨r⟩⟩).ref z hz) o) :
    M.Ind (M.necEval (env.ref Y hY : M.frame.Nec C v) ⟨w, ⟨r⟩⟩) o := by
  let a : M.frame.Acc v := ⟨w, ⟨r⟩⟩
  have h₁ := (sat_holeAt _ (env.boxPush a) _ _).mp (hsat a (M.frame.someBack a))
  let c := interp (env.boxPush a) (Term.eta (σ := σ) (.step Y .keep) (.VTypeBox C)
    (Ctx.ref_keep_of' hF hY rfl))
  have hI : M.Ind (A := .VTypeProd C (.VTypeBox C)) (w := w)
      (interp (env.boxPush a) (Term.eta (σ := σ) z C hz), c) (o, c) :=
    hM.pair (by rw [interp_eta]; exact hi) (M.Ind_refl _)
  have hnp : Ctx.empty.NoProjLast := fun _ _ h => by simp [Ctx.empty] at h
  have h₂ := (hM.inv (Ctx.Presented.tame _) hnp (Env.empty w) _ _ _ hI).mp h₁
  let oc : M.frame.Dom (.VTypeProd C (.VTypeBox C)) w := (o, c)
  let env₀ := (Env.empty w).extend (.bnd 0) oc
  have hsnd : (Ctx.empty.insert (.bnd 0) (.VTypeProd C (.VTypeBox C))).ref
      (.step (.root (.bnd 0)) .snd) = some (.VTypeBox C) :=
    Ctx.ref_snd_of (Ctx.ref_insert_root _ _ _)
  have hown := (OutLeg.sat_back_rt hS env₀ .nec
    (Term.shift (Ctx.shifts_boxIn_boxIn hF _) (Term.eta (σ := σ)
      (VarSymb.step (.root (.bnd 0)) .snd).inner C (Ctx.ref_inner hsnd)))
    (Term.eta (.step (.root (.bnd 0)) .fst) C (Ctx.ref_fst_of (Ctx.ref_insert_root _ _ _)))
    h₂).own hT hS
  have hown' : M.Ind (interp ((env₀.boxPush (M.frame.reflAcc hT w)).boxPush
      (M.frame.reflAcc hT w)) (Term.shift (Ctx.shifts_boxIn_boxIn hF _) (Term.eta (σ := σ)
        (VarSymb.step (.root (.bnd 0)) .snd).inner C (Ctx.ref_inner hsnd))))
      (interp env₀ (Term.eta (σ := σ) (.step (.root (.bnd 0)) .fst) C
        (Ctx.ref_fst_of (Ctx.ref_insert_root _ _ _)))) := hown
  have e₂ : env₀.ref (.step (.root (.bnd 0)) .snd) hsnd = c := by
    have := interp_eta_slot_snd (σ := σ) (Env.empty w) oc hsnd
    rwa [interp_eta] at this
  have hc : c = M.necEval (M.ops.necDup hF (env.ref Y hY)) a := by
    change interp (env.boxPush a) (Term.eta (σ := σ) _ _ _) = _
    rw [interp_eta, Env.ref, dif_neg (by decide : ¬ Step.keep.isStruct = true)]
    rfl
  rw [interp_eta_slot_fst, interp_shift (Env.shiftAgree_twoBox hF env₀ _ _), interp_eta,
    Env.ref_inner _ _ hsnd, e₂, hc, M.necDup_eval] at hown'
  exact (congrArg (fun x : M.frame.R v w =>
    M.Ind (M.necEval (env.ref Y hY : M.frame.Nec C v) ⟨w, ⟨x⟩⟩) o)
    (@Subsingleton.elim _ (M.frame.homeUnique hS) (M.frame.trans hF r
      (M.frame.trans hF (M.frame.refl hT w) (M.frame.refl hT w))) r)).mp hown'

/-- `Ind` passes to first components. -/
theorem ind_fst (hM : M.IndInvariant) {A B : VarType} {w : M.frame.W}
    {x y : M.frame.Dom (.VTypeProd A B) w} (h : M.Ind x y) : M.Ind x.1 y.1 := by
  have := hM.map (Term.eta (σ := σ) (.step (.root (.bnd 0)) .fst) A
    (Ctx.ref_fst_of (Ctx.ref_insert_root _ _ _))) h
  simpa only [holeVal, interp_eta_slot_fst] using this

/-- `Ind` passes to second components. -/
theorem ind_snd (hM : M.IndInvariant) {A B : VarType} {w : M.frame.W}
    {x y : M.frame.Dom (.VTypeProd A B) w} (h : M.Ind x y) : M.Ind x.2 y.2 := by
  have := hM.map (Term.eta (σ := σ) (.step (.root (.bnd 0)) .snd) B
    (Ctx.ref_snd_of (Ctx.ref_insert_root _ _ _))) h
  simpa only [holeVal, interp_eta_slot_snd] using this

/-- The object's own value inside a value with companions. -/
def compsHead (A : VarType) : (cs : List (List Step)) → {w : M.frame.W} →
    M.frame.Dom (A.compsFlat cs) w → M.frame.Dom A w
  | [], _, z => z
  | _ :: ps, _, z => compsHead A ps z.1

/-- The object out there is what its packed contents say, read along the way home. -/
def NReads : (N : NShape) → {v w : M.frame.W} → M.frame.Dom N.ty v → M.frame.R v w →
    M.frame.Dom N.flat w → Prop
  | .boxC A cs _, _, w, e, r, z =>
      M.necEval (e : M.frame.Nec A _) ⟨w, ⟨r⟩⟩ = compsHead (M := M) A cs z
  | .prod R S, _, _, e, r, z => NReads R e.1 r z.1 ∧ NReads S e.2 r z.2

/-- ⭐The companions' ties give the object's return. -/
theorem compsBack_of_ties (hS : ModalSys.BStrong = true) (hT : ModalSys.T = true)
    (hF : ModalSys.Four = true) (hM : M.IndInvariant) {Ω : Ctx} {d : ℕ}
    (hs : Ω.SlotsFrom d) {v : M.frame.W} (env : M.Env Ω v) {A : VarType} (e : VarSymb)
    (he : Ω.ref e = some (.VTypeBox A)) : ∀ (cs : List (List Step)) (h : A.CompOk cs)
    (z : VarSymb) (hz : Ω.boxIn.ref z = some (A.compsFlat cs)),
    M.sat env (WFF.cTies hS hF hs e he cs h z hz) → ∀ {w : M.frame.W} (r : M.frame.R v w)
    (o : M.frame.Dom (A.compsFlat cs) w),
    M.necEval (env.ref e he : M.frame.Nec A v) ⟨w, ⟨r⟩⟩ =
      compsHead (M := M) A cs ((env.boxPush ⟨w, ⟨r⟩⟩).ref z hz) →
    M.Ind ((env.boxPush ⟨w, ⟨r⟩⟩).ref z hz) o → M.compsBack A cs (env.ref e he) r o
  | [], _, _, _, _, _, r, o, hread, hi => by
      change M.Ind _ o
      rw [hread]
      exact hi
  | q :: ps, h, z, hz, hsat, w, r, o, hread, hi => by
      obtain ⟨-, hall, -⟩ := h.resolve_left (List.cons_ne_nil _ _)
      have hfst : (env.boxPush ⟨w, ⟨r⟩⟩).ref (.step z .fst) (Ctx.ref_fst_of hz) =
          ((env.boxPush ⟨w, ⟨r⟩⟩).ref z hz).1 := Env.ref_fst _ hz _
      have hsnd : (env.boxPush ⟨w, ⟨r⟩⟩).ref (.step z .snd) (Ctx.ref_snd_of hz) =
          ((env.boxPush ⟨w, ⟨r⟩⟩).ref z hz).2 := Env.ref_snd _ hz _
      refine ⟨compsBack_of_ties hS hT hF hM hs env e he ps h.tail _ _ hsat.2 r o.1
        (by rw [hfst]; exact hread) (by rw [hfst]; exact ind_fst hM hi), ?_⟩
      refine (iff_of_eq (dif_pos hT)).mpr (compBack_of_ind hT (.VTypeBox A) (.here :: q) _ r o.2
        (hall q List.mem_cons_self) ?_)
      rw [← necEval_ref_compRead hT env r (.here :: q) he (h.ref_head he)
        (hall q List.mem_cons_self)]
      exact ind_of_tie hS hT hF hM hs env (h.ref_head he) _ hsat.1 r o.2
        (by rw [hsnd]; exact ind_snd hM hi)

/-- ⭐**The ties give the return at every necessary shape**: if the packed object's reading along
    the way home is `Ind` to `o`, then the object comes back as `o`. -/
theorem nComesBack_of_ties (hS : ModalSys.BStrong = true) (hT : ModalSys.T = true)
    (hF : ModalSys.Four = true) (hM : M.IndInvariant) {Ω : Ctx} {d : ℕ}
    (hs : Ω.SlotsFrom d) {v : M.frame.W} (env : M.Env Ω v) : ∀ (N : NShape) (e : VarSymb)
    (he : Ω.ref e = some N.ty) (z : VarSymb) (hz : Ω.boxIn.ref z = some N.flat),
    M.sat env (WFF.nTies hS hF hs N e he z hz) → ∀ {w : M.frame.W} (r : M.frame.R v w)
    (o : M.frame.Dom N.flat w), NReads N (env.ref e he) r ((env.boxPush ⟨w, ⟨r⟩⟩).ref z hz) →
    M.Ind ((env.boxPush ⟨w, ⟨r⟩⟩).ref z hz) o → M.NComesBack N (env.ref e he) r o
  | .boxC _ cs h, e, he, z, hz, hsat, _, r, o, hread, hi =>
      compsBack_of_ties hS hT hF hM hs env e he cs h z hz hsat r o hread hi
  | .prod R S, _, he, _, hz, hsat, _, r, o, hread, hi => by
      have hf₁ := Env.ref_fst env he (Ctx.ref_fst_of he)
      have hf₂ := Env.ref_snd env he (Ctx.ref_snd_of he)
      have hz₁ := Env.ref_fst (env.boxPush ⟨_, ⟨r⟩⟩) hz (Ctx.ref_fst_of hz)
      have hz₂ := Env.ref_snd (env.boxPush ⟨_, ⟨r⟩⟩) hz (Ctx.ref_snd_of hz)
      refine ⟨?_, ?_⟩
      · rw [← hf₁]
        exact nComesBack_of_ties hS hT hF hM hs env R _ _ _ _ hsat.1 r o.1
          (by rw [hf₁, hz₁]; exact hread.1) (by rw [hz₁]; exact ind_fst hM hi)
      · rw [← hf₂]
        exact nComesBack_of_ties hS hT hF hM hs env S _ _ _ _ hsat.2 r o.2
          (by rw [hf₂, hz₂]; exact hread.2) (by rw [hz₂]; exact ind_snd hM hi)

end Model

end V12M
