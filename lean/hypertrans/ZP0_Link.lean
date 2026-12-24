import HTR8
import ZP8a

/-! # ZP0: link between `divSeries` evaluated at `eT τ` and `ZP8.Gfun`

For `τ` in the upper half-plane, `ev (eT τ) divSeries = Gfun (-I * τ)`; the two series agree termwise. -/

namespace HT.R.ZP0

open Complex Real HT.W HT.R

theorem ev_eT_divSeries_eq_Gfun (τ : ℂ) :
    ev (eT τ) divSeries = HT.R.ZP8.Gfun (-I * τ) := by
  unfold ev HT.R.ZP8.Gfun HT.R.ZP8.Gterm eT
  congr 1
  funext n
  rw [coeff_divSeries, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring_nf


/-- The statement in the form requested (for `0 < τ.im`; it in fact holds for all `τ`). -/
theorem ev_eT_divSeries_eq_Gfun' (τ : ℂ) (_hτ : 0 < τ.im) :
    ev (eT τ) divSeries = HT.R.ZP8.Gfun (-I * τ) := ev_eT_divSeries_eq_Gfun τ

end HT.R.ZP0

#print axioms HT.R.ZP0.ev_eT_divSeries_eq_Gfun'
