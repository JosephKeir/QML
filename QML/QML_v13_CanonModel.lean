import QML.QML_v13_CanonOps

/-!
# QML v13 — the canonical model

With the strong laws (spec §5.16), from what a world has been built to have (`World.cover`):
* ⭐`tBox`, `tDia`: an object of a world is the value there of a necessary object of its own, and the
  content there of a possible one;
* ⭐`fBox`, `fDia`: a necessary (possible) object of a child is one of the parent's, kept.  Along a
  longer arrow, child by child;
* `someExt`: some possible object is present somewhere.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} [ModalSys.UpArrows] [Countable σ.FuncSyms] [Countable σ.RelSyms]

namespace World

/-! ## Names read at a descendant -/

theorem val_eta (u : World σ) (T : VarType) {v : VarSymb} {n m : ℕ}
    (h : (u.ctx n).ty v = some T) (h' : (u.ctx m).ty v = some T) :
    u.val T (Term.eta T v h) = u.val T (Term.eta T v h') := by
  rw [← u.val_mono T (Nat.le_max_left n m), ← u.val_mono T (Nat.le_max_right n m), Term.mono_eta,
    Term.mono_eta]

/-- The same for equal addresses. -/
theorem val_eta' (u : World σ) (T : VarType) {v v' : VarSymb} (e : v = v') {n m : ℕ}
    (h : (u.ctx n).ty v = some T) (h' : (u.ctx m).ty v' = some T) :
    u.val T (Term.eta T v h) = u.val T (Term.eta T v' h') := by
  subst e
  exact val_eta u T h h'

/-- The ancestor's typing of an address a descendant steps from. -/
theorem Desc.below_ty {d : ℕ} {u u' : World σ} (hc : Desc d u' u) {n : ℕ} {x : VarSymb}
    {U : VarType} (hx : (u.L n).ref x = some U) (hl : x.layer = u'.top) :
    ∃ m, (u'.ctx m).ty x = some U := by
  obtain ⟨m, hm⟩ := hc.down n
  exact ⟨m, Ctx.ty_iff.mpr ⟨hl, hm.ref x (Stack.ref_take hx (Nat.le_of_eq hl))⟩⟩

variable {w v : World σ}

/-- A necessary object's name, read at a descendant. -/
theorem necVal_eta {d : ℕ} (hd : ModalSys.arr d = true) (hv : Desc d w v) (ha : w.Acc v)
    {A : VarType} {o : VarSymb} {n m : ℕ} (ho : (w.ctx n).ty o = some (.VTypeBox A))
    (h : (v.ctx m).ty (.step o (.box d)) = some A) :
    necVal (w.ob (Term.eta (.VTypeBox A) o ho)) ha = v.val A (Term.eta A _ h) := by
  obtain ⟨M, hM⟩ := hv.push_moves hd (Γ := w.ctx n) rfl (w.ctx_in n)
  refine (necVal_ob hd hv ha (Term.eta (.VTypeBox A) o ho) hM).trans ?_
  simp only [Term.eta, Term.boxBody, Term.move_eta]
  exact val_eta' _ _ (SubE.move_step_one (fun _ _ => rfl) (Ctx.ty_iff.mp ho).1 .box
    fun _ => rfl) _ _

theorem move_dia {d : ℕ} {o : VarSymb} {n : ℕ} {T : VarType} (ho : (w.ctx n).ty o = some T) :
    (VarSymb.step o (.dia 1)).move (dropMap w.top d) = .step o (.dia d) :=
  SubE.move_step_one (fun _ _ => rfl) (Ctx.ty_iff.mp ho).1 .dia fun _ => rfl

/-- A possible object's name, read at a descendant: present where its content is opened. -/
theorem posExt_eta {d : ℕ} (hd : ModalSys.arr d = true) (hv : Desc d w v) {A : VarType}
    {o : VarSymb} {n : ℕ} (ho : (w.ctx n).ty o = some (.VTypeDia A)) :
    posExt (w.ob (Term.eta (.VTypeDia A) o ho)) v ↔ v.Opened (.step o (.dia d)) := by
  rw [← move_dia (d := d) ho]
  exact posExt_ob hd hv _

theorem posVal_eta {d : ℕ} (hd : ModalSys.arr d = true) (hv : Desc d w v)
    {A : VarType} {o : VarSymb} {n m : ℕ} (ho : (w.ctx n).ty o = some (.VTypeDia A))
    (hp : posExt (w.ob (Term.eta (.VTypeDia A) o ho)) v)
    (h : (v.ctx m).ty (.step o (.dia d)) = some A) :
    posVal (w.ob (Term.eta (.VTypeDia A) o ho)) hp = v.val A (Term.eta A _ h) := by
  obtain ⟨M, hM⟩ := hv.open_moves hd (n := n) ((posExt_ob hd hv _).mp hp)
  refine (posVal_ob hd hv (Term.eta (.VTypeDia A) o ho) hp hM).trans ?_
  simp only [Term.eta, Term.diaBody, Term.move_eta]
  exact val_eta' _ _ (move_dia ho) _ _

/-! ## The strong laws -/

theorem exists_tBox (hT : ModalSys.T = true) (hS : ModalSys.TStrong = true) {A : VarType}
    (a : (cframe σ).Dom A w) (ha : w.Acc w) : ∃ q : w.Obj (.VTypeBox A), necVal q ha = a := by
  obtain ⟨n, t, rfl⟩ := exists_val A a
  obtain ⟨m, h, o, ho, hl, hs⟩ := w.cover (.tBox hT hS A) (Nat.zero_le _) n t
  have hty : (w.ctx m).ty o = some (.VTypeBox A) := Ctx.ty_iff.mpr ⟨hl, ho⟩
  refine ⟨w.ob (Term.eta _ o hty), (necVal_eta (ModalSys.arr_zero hT) (.refl w) ha hty
    (Ctx.ty_boxD ho hl (ModalSys.arr_zero hT))).trans ?_⟩
  exact ((val_eq_iff A).mpr hs).trans (val_mono A h t)

theorem exists_tDia (hT : ModalSys.T = true) (hS : ModalSys.TStrongW = true) {A : VarType}
    (a : (cframe σ).Dom A w) : ∃ (q : w.Obj (.VTypeDia A)) (hp : posExt q w), posVal q hp = a := by
  obtain ⟨n, t, rfl⟩ := exists_val A a
  obtain ⟨m, h, o, ho, hl, hs⟩ := w.cover (.tDia hT hS A) (Nat.zero_le _) n t
  have hty : (w.ctx m).ty o = some (.VTypeDia A) := Ctx.ty_iff.mpr ⟨hl, ho⟩
  obtain ⟨hop, hs⟩ := (optx_iff (Γ := w.ctx m) rfl (w.ctx_in m)).mp hs
  obtain ⟨k, hk⟩ := hop.le (Γ := w.ctx m) rfl (w.ctx_in m)
  have hp := (posExt_eta (ModalSys.arr_zero hT) (.refl w) hty).mpr hop
  have hc := hk.ty (Ctx.ty_opened (Ctx.wit_diaD ho hl (ModalSys.arr_zero hT)))
  refine ⟨_, hp, (posVal_eta (ModalSys.arr_zero hT) (.refl w) hty hp hc).trans ?_⟩
  have hs' := hs.mono hk (w.ctx_in k)
  rw [WFF.eqH_mono, Term.mono_eta, Term.mono_mono, Term.mono_mono] at hs'
  exact ((val_eq_iff A).mpr hs').trans (w.val_mono' A _ (Ctx.Le.refl (w.ctx n)) t |>.trans
    (by rw [Term.mono_self]))

theorem exists_someExt (hS : ModalSys.DStrongW = true) (w : World σ) :
    ∃ (q : w.Obj (.VTypeDia .VTypeOne)) (v : World σ), posExt q v := by
  obtain ⟨m, h, o, ho, hl, hs⟩ := w.cover (.dExt hS) (Nat.zero_le _) 0 .unit
  have hty : (w.ctx m).ty o = some (.VTypeDia .VTypeOne) := Ctx.ty_iff.mpr ⟨hl, ho⟩
  by_contra hno
  refine (neg_iff (Γ := w.ctx m) rfl (w.ctx_in m)).mp hs ((box_iff (Γ := w.ctx m) rfl
    (w.ctx_in m)).mpr fun v hv => ?_)
  have hin := hv.push_in (Γ := w.ctx m) rfl (w.ctx_in m)
  refine (neg_iff (Γ := (w.ctx m).push) hv.top.symm hin).mpr fun h' => hno
    ⟨w.ob (Term.eta _ o hty), v, (posExt_eta ModalSys.arr_one hv.desc hty).mpr
      ((optx_top_iff (Γ := (w.ctx m).push) hv.top.symm hin).mp h')⟩

/-! ### 4's operations on objects -/

theorem necDup_val (h4 : ModalSys.Four = true) {A : VarType} (q : w.Obj (.VTypeBox A)) {u : World σ}
    (ha : w.Acc v) (hb : v.Acc u) (hc : w.Acc u) :
    necVal (w := v) (necVal (mapOb (.boxDup h4 A) q) ha : (cframe σ).Dom (.VTypeBox A) v) hb =
      necVal q hc := by
  obtain ⟨n, t, rfl, e⟩ := mapOb_spec (.boxDup h4 A) q
  rw [e]
  exact boxDup_spec h4 t ha hb hc

theorem posDup_iff (h4 : ModalSys.Four = true) {A : VarType} (q : w.Obj (.VTypeDia A)) {u : World σ}
    (ha : w.Acc v) : posExt (w := v) (necVal (mapOb (.diaDup h4 A) q) ha :
      (cframe σ).Dom (.VTypeDia A) v) u ↔ v.Acc u ∧ posExt q u := by
  obtain ⟨n, t, rfl, e⟩ := mapOb_spec (.diaDup h4 A) q
  rw [e]
  exact (diaDup_spec h4 t ha).1

theorem posDup_val' (h4 : ModalSys.Four = true) {A : VarType} (q : w.Obj (.VTypeDia A))
    {u : World σ} (ha : w.Acc v) (hp : posExt (w := v) (necVal (mapOb (.diaDup h4 A) q) ha :
      (cframe σ).Dom (.VTypeDia A) v) u) (hq : posExt q u) :
    posVal (w := v) _ hp = posVal _ hq := by
  obtain ⟨n, t, rfl, e⟩ := mapOb_spec (.diaDup h4 A) q
  have key : ∀ (p : w.Obj (.VTypeBox (.VTypeDia A)))
      (hp : posExt (w := v) (necVal p ha : (cframe σ).Dom (.VTypeDia A) v) u),
      p = w.ob ((Comb.diaDup h4 A).tm t) → posVal (w := v) _ hp = posVal _ hq := by
    rintro _ hp rfl
    exact (diaDup_spec h4 t ha).2 hp hq
  exact key _ hp e

/-! ### Strong 4 -/

/-- At a child, from what the child has been built to have. -/
theorem Child.exists_fBox (h4 : ModalSys.Four = true) (hS : ModalSys.FourStrong = true)
    (hv : w.Child v) (ha : w.Acc v) {A : VarType} (p : v.Obj (.VTypeBox A)) :
    ∃ q : w.Obj (.VTypeBox A), necVal (mapOb (.boxDup h4 A) q) ha = p := by
  obtain ⟨n, t, rfl⟩ := exists_ob p
  obtain ⟨m, h, o, ho, hl, hs⟩ := v.cover (.fBox h4 hS A) (by rw [hv.top]; omega) n t
  obtain ⟨k, hty⟩ := hv.desc.below_ty ho (u' := w) (by have := hv.top; omega)
  refine ⟨w.ob (Term.eta _ o hty), ?_⟩
  have e : mapOb (.boxDup h4 A) (w.ob (Term.eta _ o hty)) =
      w.ob ((Comb.boxDup h4 A).tm (Term.eta (.VTypeBox A) o hty)) :=
    eval_val (.boxDup h4 A) w (Term.eta (.VTypeBox A) o hty)
  obtain ⟨K, hK⟩ := hv.push_le (Γ := w.ctx k) rfl (w.ctx_in k)
  rw [e, necVal_child hv ha _ hK]
  refine Eq.trans ?_ ((ob_eq_iff.mpr hs).trans (ob_mono h t))
  refine (ob_mono (Nat.le_max_left K m) _).symm.trans
    (Eq.trans (congrArg (v.ob (n := max K m)) ?_) (ob_mono (Nat.le_max_right K m) _))
  simp only [Comb.tm, Term.eta, Term.boxBody, Term.keepBox, Term.mono, Term.move_eta, Term.mono_eta]
  exact congrArg Term.boxtm (Term.eta_congr A (SubE.move_step_one (fun _ _ => rfl)
    (Ctx.ty_iff.mp hty).1 .box fun _ => rfl) _ _)

theorem Child.exists_fDia (h4 : ModalSys.Four = true) (hS : ModalSys.FourStrongW = true)
    (hv : w.Child v) (ha : w.Acc v) {A : VarType} (p : v.Obj (.VTypeDia A)) :
    ∃ q : w.Obj (.VTypeDia A), necVal (mapOb (.diaDup h4 A) q) ha = p := by
  obtain ⟨n, t, rfl⟩ := exists_ob p
  obtain ⟨m, h, o, ho, hl, hs⟩ := v.cover (.fDia h4 hS A) (by rw [hv.top]; omega) n t
  obtain ⟨k, hty⟩ := hv.desc.below_ty ho (u' := w) (by have := hv.top; omega)
  refine ⟨w.ob (Term.eta _ o hty), ?_⟩
  have e : mapOb (.diaDup h4 A) (w.ob (Term.eta _ o hty)) =
      w.ob ((Comb.diaDup h4 A).tm (Term.eta (.VTypeDia A) o hty)) :=
    eval_val (.diaDup h4 A) w (Term.eta (.VTypeDia A) o hty)
  obtain ⟨K, hK⟩ := hv.push_le (Γ := w.ctx k) rfl (w.ctx_in k)
  rw [e, necVal_child hv ha _ hK]
  refine Eq.trans ?_ ((ob_eq_iff.mpr hs).trans (ob_mono h t))
  refine (ob_mono (Nat.le_max_left K m) _).symm.trans
    (Eq.trans (congrArg (v.ob (n := max K m)) ?_) (ob_mono (Nat.le_max_right K m) _))
  simp only [Comb.tm, Term.eta, Term.boxBody, Term.diaIdx, Term.diaBody, Term.keepDia, Term.mono,
    Term.move_eta, Term.mono_eta]
  refine Term.diatm_congr_wit (move_dia hty) _ _ ?_
  rw [Term.mono_eta]
  exact Term.eta_congr A (move_dia hty) _ _

/-- ⭐**Strong 4, along any arrow**: one child at a time. -/
theorem Desc.exists_fBox (h4 : ModalSys.Four = true) (hS : ModalSys.FourStrong = true) {d : ℕ}
    (hv : Desc d w v) (hd : ModalSys.arr d = true) {A : VarType} : ∀ p : v.Obj (.VTypeBox A),
    ∃ q : w.Obj (.VTypeBox A), ∀ ha : w.Acc v, necVal (mapOb (.boxDup h4 A) q) ha = p := by
  induction hv with
  | refl w => exact fun p => ⟨p, fun ha => nec_ext fun u hu => necDup_val h4 p ha hu hu⟩
  | @step d w u v hu hc ih =>
      intro p
      obtain ⟨p', hp'⟩ := hc.exists_fBox h4 hS hc.acc p
      cases d with
      | zero =>
          cases hu
          exact ⟨p', fun _ => hp'⟩
      | succ d =>
          have hd' : ModalSys.arr (d + 1) = true := by
            cases d with
            | zero => exact ModalSys.arr_one
            | succ d => exact ModalSys.arr_two h4 (by omega)
          obtain ⟨q, hq⟩ := ih hd' p'
          have hwu : w.Acc u := ⟨_, hd', hu⟩
          refine ⟨q, fun ha => nec_ext fun x hx => ?_⟩
          have hux : u.Acc x := (cframe σ).trans h4 hc.acc hx
          have hwx : w.Acc x := (cframe σ).trans h4 ha hx
          rw [necDup_val h4 q ha hx hwx, ← hp', necDup_val h4 p' hc.acc hx hux, ← hq hwu,
            necDup_val h4 q hwu hux hwx]

theorem Desc.exists_fDia (h4 : ModalSys.Four = true) (hS : ModalSys.FourStrongW = true) {d : ℕ}
    (hv : Desc d w v) (hd : ModalSys.arr d = true) {A : VarType} : ∀ p : v.Obj (.VTypeDia A),
    ∃ q : w.Obj (.VTypeDia A), ∀ ha : w.Acc v, necVal (mapOb (.diaDup h4 A) q) ha = p := by
  induction hv with
  | refl w =>
      refine fun p => ⟨p, fun ha => pos_ext (fun u => (posDup_iff h4 p ha).trans
        ⟨fun h => h.2, fun h => ⟨posExt_acc h, h⟩⟩) fun u hp hq => posDup_val' h4 p ha hp hq⟩
  | @step d w u v hu hc ih =>
      intro p
      obtain ⟨p', hp'⟩ := hc.exists_fDia h4 hS hc.acc p
      cases d with
      | zero =>
          cases hu
          exact ⟨p', fun _ => hp'⟩
      | succ d =>
          have hd' : ModalSys.arr (d + 1) = true := by
            cases d with
            | zero => exact ModalSys.arr_one
            | succ d => exact ModalSys.arr_two h4 (by omega)
          obtain ⟨q, hq⟩ := ih hd' p'
          have hwu : w.Acc u := ⟨_, hd', hu⟩
          subst hp'
          obtain rfl := hq hwu
          refine ⟨q, fun ha => pos_ext (fun x => ?_) fun x h₁ h₂ => ?_⟩
          · rw [posDup_iff h4 q ha, posDup_iff h4 _ hc.acc, posDup_iff h4 q hwu]
            exact ⟨fun h => ⟨h.1, (cframe σ).trans h4 hc.acc h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
          · have k₁ := (posDup_iff h4 q ha).mp h₁
            have k₂ := (posDup_iff h4 _ hc.acc).mp h₂
            rw [posDup_val' h4 q ha h₁ k₁.2, posDup_val' h4 _ hc.acc h₂ k₂.2,
              posDup_val' h4 q hwu k₂.2 k₁.2]

end World

/-- ⭐**The canonical model.** -/
noncomputable def cmodel (σ : Signature) [Countable σ.FuncSyms] [Countable σ.RelSyms] :
    Model.{0} σ where
  frame := cframe σ
  relInterp r w d := World.relObj w r d
  necEval q _ hv := World.necVal q hv
  posExt q v := World.posExt q v
  posExt_R _ _ hp := World.posExt_acc hp
  posVal q _ hp := World.posVal q hp
  nec_inj h := World.nec_ext h
  pos_inj he h := World.pos_ext he h
  ops := cops σ
  necMap_eval G q _ hv := World.necVal_map G (World.eval_val G) q hv
  necPair_eval p q _ hv := World.necVal_pair p q hv
  posMap_ext G q _ := World.posExt_map G q
  posMap_val G q _ hp := World.posVal_map G (World.eval_val G) q hp _
  posStrength_ext p q _ := World.posExt_strength p q
  posStrength_val p q _ hp := World.posVal_strength p q hp _ _
  necHere_eval _ _ _ _ := rfl
  necDup_eval h4 {_ _} q _ ha _ hb := World.necDup_val h4 q ha hb _
  posDup_ext h4 {_ _} q _ ha _ := World.posDup_iff h4 q ha
  posDup_val h4 {_ _} q _ ha _ hp hq := World.posDup_val' h4 q ha hp hq
  tBox hT hS {_ _} a := World.exists_tBox hT hS a _
  tDia hT hS {_ _} a := World.exists_tDia hT hS a
  fBox h4 hS {_ _ _} ha p := ha.elim fun _ h => (h.2.exists_fBox h4 hS h.1 p).imp fun _ hq => hq ha
  fDia h4 hS {_ _ _} ha p := ha.elim fun _ h => (h.2.exists_fDia h4 hS h.1 p).imp fun _ hq => hq ha
  someExt hS w := World.exists_someExt hS w

end V13
