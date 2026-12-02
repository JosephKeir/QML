import QML.QML_v13_WFF

/-!
# QML v13 — weakening

Terms and formulas move along an inclusion of contexts (`Ctx.Le`), and through every former:
inclusion passes into `□` (`Ctx.Le.push`), `⇑` (`Ctx.Le.down`), binders (`Ctx.Le.bind`) and `◇⁰`
(`Ctx.Le.openW`).  No side conditions: slots shadow, and layers are compared one by one.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

mutual
  /-- Weakening of function applications. -/
  def Func.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') : {n : ℕ} → Func σ Γ n → Func σ Γ' n
    | _, .F f => .F f
    | _, .eval f t => .eval (Func.mono h f) (Term.mono h t)

  /-- ⭐**Weakening of terms.** -/
  def Term.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') : {T : VarType} → {a : Ann T} → Term σ Γ T a →
      Term σ Γ' T a
    | _, _, .var v hv => .var v (h.ty hv)
    | _, _, .func f => .func (Func.mono h f)
    | _, _, .unit => .unit
    | _, _, .pair t s => .pair (Term.mono h t) (Term.mono h s)
    | _, _, .boxtm t => .boxtm (Term.mono h.push t)
    | _, _, .diatm x hx t => .diatm x (hx.imp fun _ hX => h.ty hX) (Term.mono (h.push.openW _) t)
end

/-- Weakening of relation applications. -/
def Rel.mono {Γ Γ' : Ctx} (h : Γ.Le Γ') : {n : ℕ} → Rel σ Γ n → Rel σ Γ' n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.mono h ρ) (Term.mono h t)

/-- ⭐**Weakening of formulas.** -/
def WFF.mono : {Γ Γ' : Ctx} → Γ.Le Γ' → {d : ℕ} → WFF σ Γ d → WFF σ Γ' d
  | _, _, h, _, .atom ρ => .atom (Rel.mono h ρ)
  | _, _, h, _, .eq t s => .eq (Term.mono h t) (Term.mono h s)
  | _, _, _, _, .top => .top
  | _, _, _, _, .bot => .bot
  | _, _, h, _, .and φ ψ => .and (WFF.mono h φ) (WFF.mono h ψ)
  | _, _, h, _, .or φ ψ => .or (WFF.mono h φ) (WFF.mono h ψ)
  | _, _, h, _, .imp φ ψ => .imp (WFF.mono h φ) (WFF.mono h ψ)
  | _, _, h, d, .all T φ => .all T (WFF.mono (h.bind d T) φ)
  | _, _, h, d, .ex T φ => .ex T (WFF.mono (h.bind d T) φ)
  | _, _, h, _, .box φ => .box (WFF.mono h.push φ)
  | _, _, h, _, .optx y hy φ => .optx y (hy.imp fun _ hX => h.witF hX) (WFF.mono (h.openW y) φ)
  | _, _, h, _, .up hh φ => .up (h.focus ▸ hh) (WFF.mono h.down φ)

end V13
