import ZP9_Period
import ZP6e_Period

/-! # ZP9z: `∑ d(n) qⁿ` is differentially transcendental, unconditionally (ZP6 imaginary axis + ZP9 extension). -/

/-- **M2.** `∑ d(n) qⁿ` satisfies no algebraic differential equation. -/
theorem HT.R.ZP9.divisorSum_hypertranscendental : HT.W.HyperT HT.R.divSeries :=
  HT.R.ZP9.divisorSum_ht_of_imag fun _ hy => HT.R.ZP6.period_imag hy

#print axioms HT.R.ZP9.divisorSum_hypertranscendental
