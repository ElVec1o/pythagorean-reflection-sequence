import HTLJ4

/-!
# HTLJ5: the local inequality

At a root of unity `ζ` of order `N`, for a minimal annihilator `P` and a block `B` of equal valuation `wB`:
`π^M ∣ (Dm!) ∑_{i ∈ B} Pn_i(ζ) N^j u_i^N`, where `Pn_i / Q^e` is the rational approximation of the
separant `∂P/∂Y_i^{(Dm)}(f)` at precision `M`.
-/

namespace HT.LJ

open Polynomial LaurentSeries HT

noncomputable section

theorem local_ineq {W : Type*} [CommRing W] [IsDomain W] (pl : Pl W) {ι : Type*} [DecidableEq ι]
    (j : ℕ) (x u : ι → W) (w : ι → ℕ) (hx : ∀ l, x l = pl.π ^ w l * u l) (hw1 : ∀ l, 1 ≤ w l)
    (P : MvPolynomial (ι × ℕ) W[X])
    (hP : evalADEs (fun l => HT.UN.lambertJ j (x l)) P = 0)
    (B : Finset ι) (wB : ℕ) (hwB1 : 1 ≤ wB) (hB : ∀ l ∈ B, w l = wB)
    (hBI : ∀ l ∈ B, l ∈ P.vars.image Prod.fst)
    (hI : ∀ p ∈ P.vars, p.1 ∉ B → wB + 1 ≤ w p.1) (hmin : ∀ p ∈ P.vars, wB ≤ w p.1)
    (Dm : ℕ) (hD : ∀ p ∈ P.vars, p.1 ∈ B → p.2 ≤ Dm)
    (M e : ℕ) (Pn : ι → W[X])
    (hPn : ∀ i ∈ B, ((Qden W M : W[X]) : PowerSeries W) ^ e *
      evalADEs (fun l => if l ∈ P.vars.image Prod.fst then trunc j (x l) M else 0)
        (MvPolynomial.pderiv (i, Dm) P) = Pn i)
    (N : ℕ) (hNM : M ≤ N) (hN1 : 1 ≤ N) (ζ : W) (hζ : ζ ^ N = 1) (hNu : IsUnit (N : W))
    (hcu : ∀ k, ¬ N ∣ k → IsUnit (1 - ζ ^ k)) :
    pl.π ^ M ∣ (((1 : ℕ).ascFactorial Dm : ℕ) : W) *
      ∑ i ∈ B, (Pn i).eval ζ * (u i ^ N * (N : W) ^ j) := by
  classical
  set π := pl.π with hπdef
  set I0 : Finset ι := P.vars.image Prod.fst with hI0
  have hI0mem : ∀ l ∈ I0, ∃ p ∈ P.vars, p.1 = l := fun l hl => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hl
    exact ⟨p, hp, rfl⟩
  have hwl : ∀ l ∈ I0, wB ≤ w l := fun l hl => by
    obtain ⟨p, hp, rfl⟩ := hI0mem l hl
    exact hmin p hp
  have hwlB : ∀ l ∈ I0, l ∉ B → wB + 1 ≤ w l := fun l hl hlB => by
    obtain ⟨p, hp, rfl⟩ := hI0mem l hl
    exact hI p hp hlB
  set μ : ℕ := N * (wB + 1) with hμ
  have hμ1 : 1 ≤ μ := by rw [hμ]; nlinarith
  set A := W ⧸ Ideal.span {π ^ μ} with hAdef
  let ψ : W →+* A := Ideal.Quotient.mk _
  haveI : Nontrivial A := pl.nontrivial hμ1
  have hA : ∀ y : A, IsUnit y ∨ IsNilpotent y := pl.unit_or_nilp μ
  have hψ0 : ∀ y : W, ψ y = 0 ↔ π ^ μ ∣ y := fun y => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  set c : A := ψ ζ with hcdef
  have hc : c ^ N = 1 := by rw [hcdef, ← map_pow, hζ, map_one]
  have hNuA : IsUnit (N : A) := by simpa using hNu.map ψ
  have hcuA : ∀ k, ¬ N ∣ k → IsUnit (1 - c ^ k) := fun k hk => by
    have := (hcu k hk).map ψ
    simpa [hcdef] using this
  obtain ⟨R, a, hR, hR0, ha, haN⟩ := termExp ψ c N hN1 hc hNuA hcuA
  have ha0 : a 0 = 0 := ha 0 (by omega)
  -- the families
  set g : ι → PowerSeries A := fun l => if l ∈ I0 then regPart ψ j (x l) R (2 * N) else 0 with hg
  set α : ι → A := fun l => if l ∈ I0 then polPart ψ j (x l) a (2 * N) else 0 with hα
  set g0 : ι → PowerSeries A := fun l => if l ∈ I0 then regPart ψ j (x l) R M else 0 with hg0
  have hxpow : ∀ l k, x l ^ k = π ^ (w l * k) * u l ^ k := fun l k => by
    rw [hx l, mul_pow, ← pow_mul]
  -- polar coefficients
  have hαB : ∀ l ∈ B, α l = ψ (π ^ (N * wB)) * (ψ (u l ^ N * (N : W) ^ j) * a N) := by
    intro l hl
    rw [hα]
    simp only [if_pos (hBI l hl)]
    rw [polPart_eq ψ j (x l) a N hN1 ha, hxpow, hB l hl, mul_comm wB N, mul_assoc, map_mul, mul_assoc,
      map_mul]
  have hαout : ∀ l, l ∈ I0 → l ∉ B → α l = 0 := by
    intro l hl hlB
    rw [hα]
    simp only [if_pos hl]
    rw [polPart_eq ψ j (x l) a N hN1 ha, hxpow]
    have h1 : ψ (π ^ (w l * N) * u l ^ N * (N : W) ^ j) = 0 := by
      rw [hψ0]
      refine Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow π ?_) _) _
      have := hwlB l hl hlB
      rw [hμ]; nlinarith
    rw [h1, zero_mul]
  have hα0 : ∀ i, i ∉ B → α i = 0 := by
    intro i hi
    by_cases hi0 : i ∈ I0
    · exact hαout i hi0 hi
    · simp [hα, hi0]
  have hαα : ∀ i ∈ B, ∀ k ∈ B, α i * α k = 0 := by
    intro i hi k hk
    rw [hαB i hi, hαB k hk]
    have : ψ (π ^ (N * wB)) * ψ (π ^ (N * wB)) = 0 := by
      rw [← map_mul, hψ0, ← pow_add]
      refine pow_dvd_pow π ?_
      rw [hμ]; nlinarith
    calc _ = (ψ (π ^ (N * wB)) * ψ (π ^ (N * wB))) * ((ψ (u i ^ N * (N : W) ^ j) * a N) *
        (ψ (u k ^ N * (N : W) ^ j) * a N)) := by ring
      _ = 0 := by rw [this, zero_mul]
  -- the expansions
  set T : ι → PowerSeries W := fun l => if l ∈ I0 then trunc j (x l) (2 * N) else 0 with hT
  have hy : ∀ l, Rel ψ c (T l) (HahnSeries.ofPowerSeries ℤ A (g l) +
      HahnSeries.single (-1 : ℤ) (α l)) := by
    intro l
    by_cases hl : l ∈ I0
    · simp only [hT, hg, hα, if_pos hl]
      exact trunc_rel ψ c N R a hR hR0 ha0 j (x l) (2 * N) le_rfl
    · simp only [hT, hg, hα, if_neg hl, map_zero, add_zero]
      simpa using Rel.poly (ψ := ψ) (c := c) (0 : W[X])
  set f' : ι → PowerSeries W := fun l => if l ∈ I0 then HT.UN.lambertJ j (x l) else 0 with hf'
  have hf'0 : evalADEs f' P = 0 := by
    rw [← hP]
    refine MvPolynomial.eval₂_congr _ _ _ ?_
    intro i t hi ht
    have hiv : i ∈ P.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨t, MvPolynomial.mem_support_iff.2 ht, hi⟩
    have : i.1 ∈ I0 := Finset.mem_image_of_mem _ hiv
    simp only [hf', if_pos this]
  have hdiv : ∀ l, PowerSeries.C (π ^ μ) ∣ T l - f' l := by
    intro l
    by_cases hl : l ∈ I0
    · simp only [hT, hf', if_pos hl]
      rw [← neg_sub]
      refine (dvd_neg).2 ((_root_.map_dvd PowerSeries.C ?_).trans (lambertJ_sub_trunc j (x l) (2 * N)))
      rw [hxpow]
      refine Dvd.dvd.mul_right (pow_dvd_pow π ?_) _
      have := hwl l hl
      rw [hμ]; nlinarith
    · simp [hT, hf', hl]
  have hdvd : PowerSeries.C (π ^ μ) ∣ evalADEs T P := by
    have := evalADEs_congr hdiv P
    rwa [hf'0, sub_zero] at this
  have hrel := Rel.evalADEs (ψ := ψ) (c := c) hy P
  have hPy : MvPolynomial.eval₂ (xpand ψ c) (fun p : ι × ℕ => HT.D^[p.2]
      (HahnSeries.ofPowerSeries ℤ A (g p.1) + HahnSeries.single (-1 : ℤ) (α p.1))) P = 0 := by
    obtain ⟨z, hz⟩ := Rel.dvd hA hrel hdvd
    have h0 : ψ (π ^ μ) = 0 := (hψ0 _).2 dvd_rfl
    rw [hz, h0]; simp
  have F7 := block_taylor ψ c B g α hαα hα0 P Dm hD hPy
  -- comparison with the fixed-level rational approximation
  set ε : A := ψ (π ^ M) with hε
  have hgg0 : ∀ l, PowerSeries.C ε ∣ g l - g0 l := by
    intro l
    by_cases hl : l ∈ I0
    · simp only [hg, hg0, if_pos hl]
      refine regPart_sub ψ j (x l) π R M (2 * N) (by omega) (fun k hk => ?_)
      rw [hxpow]
      refine Dvd.dvd.mul_right (pow_dvd_pow π ?_) _
      have := hw1 l
      nlinarith
    · simp [hg, hg0, hl]
  have hrel0 : ∀ l, Rel ψ c ((fun l => if l ∈ I0 then trunc j (x l) M else 0) l)
      (HahnSeries.ofPowerSeries ℤ A (g0 l) + HahnSeries.single (-1 : ℤ) 0) := by
    intro l
    by_cases hl : l ∈ I0
    · simp only [hg0, if_pos hl]
      have := trunc_rel ψ c N R a hR hR0 ha0 j (x l) M (by omega)
      rwa [polPart_small ψ j (x l) a N M hNM ha] at this
    · simp only [hg0, if_neg hl, map_zero, add_zero]
      simpa using Rel.poly (ψ := ψ) (c := c) (0 : W[X])
  set Qe : W[X] := Qden W M ^ e with hQe
  set E : A := ψ (Qe.eval ζ) with hE
  set κ : ι → A := fun i => PowerSeries.constantCoeff (MvPolynomial.eval₂ (xpandS ψ c)
      (fun p : ι × ℕ => (PowerSeries.derivative A)^[p.2] (g p.1))
      (MvPolynomial.pderiv (i, Dm) P)) with hκ
  have hE' : ∀ i, ∃ t : A, i ∈ B → E * κ i = ψ ((Pn i).eval ζ) + E * ε * t := by
    intro i
    by_cases hi : i ∈ B
    · obtain ⟨t, ht⟩ := kappa_congr ψ c g g0 ε hgg0 (MvPolynomial.pderiv (i, Dm) P)
      refine ⟨t, fun _ => ?_⟩
      have hrel1 := Rel.evalADEs (ψ := ψ) (c := c) hrel0 (MvPolynomial.pderiv (i, Dm) P)
      have e1 : (fun p : ι × ℕ => HT.D^[p.2] (HahnSeries.ofPowerSeries ℤ A (g0 p.1) +
          HahnSeries.single (-1 : ℤ) (0 : A))) = fun p => HT.D^[p.2]
          (HahnSeries.ofPowerSeries ℤ A (g0 p.1)) := by
        funext p; simp
      rw [e1, eval_reg] at hrel1
      have hQ : ((Qe : W[X]) : PowerSeries W) * evalADEs
          (fun l => if l ∈ I0 then trunc j (x l) M else 0) (MvPolynomial.pderiv (i, Dm) P) =
          Pn i := by
        rw [hQe, Polynomial.coe_pow]; exact hPn i hi
      have h := Rel.of_poly hA hrel1 hQ
      rw [xpand_eq] at h
      simp only [RingHom.comp_apply] at h
      rw [← map_mul] at h
      have h2 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h)
      rw [map_mul, xpandS_constantCoeff, xpandS_constantCoeff] at h2
      have h3 : ∀ q : W[X], q.eval₂ ψ c = ψ (q.eval ζ) := fun q => Polynomial.eval₂_at_apply ψ ζ
      rw [h3, h3] at h2
      show ψ (Qe.eval ζ) * κ i = _
      have hκi : κ i = _ := ht
      rw [hκi, mul_add, h2]
      ring
    · exact ⟨0, fun h => absurd h hi⟩
  choose t ht using hE'
  set sg : A := (-1) ^ Dm with hsg
  set asc : A := (((1 : ℕ).ascFactorial Dm : ℕ) : A) with hasc
  set p : A := ψ (π ^ (N * wB)) with hp
  set aN : A := a N with haNdef
  set cc : ι → A := fun i => ψ (u i ^ N * (N : W) ^ j) with hcc
  have F7' : ∑ i ∈ B, κ i * (sg * asc * α i) = 0 := F7
  have step1 : ∑ i ∈ B, (ψ ((Pn i).eval ζ) + E * ε * t i) * (sg * asc * α i) = 0 := by
    have h1 : E * ∑ i ∈ B, κ i * (sg * asc * α i) = 0 := by rw [F7', mul_zero]
    rw [Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← ht i hi]; ring
  set X1 : A := ∑ i ∈ B, ψ ((Pn i).eval ζ) * cc i with hX1
  set X2 : A := ∑ i ∈ B, E * t i * cc i with hX2
  have step2 : sg * asc * p * aN * (X1 + ε * X2) = 0 := by
    rw [← step1]
    have h1 : ε * X2 = ∑ i ∈ B, ε * (E * t i * cc i) := by rw [hX2, Finset.mul_sum]
    rw [h1, hX1, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hαB i hi]
    simp only [hcc, hp, haNdef]
    ring
  have step3 : sg * asc * p * (X1 + ε * X2) = 0 := by
    calc sg * asc * p * (X1 + ε * X2)
        = -((N : A) * c ^ (N - 1) * aN) * (sg * asc * p * (X1 + ε * X2)) := by rw [haN]; ring
      _ = -((N : A) * c ^ (N - 1) * (sg * asc * p * aN * (X1 + ε * X2))) := by ring
      _ = 0 := by rw [step2]; ring
  obtain ⟨x2, hx2⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {π ^ μ}) (X2)
  set Z : W := ∑ i ∈ B, (Pn i).eval ζ * (u i ^ N * (N : W) ^ j) with hZ
  have hX1Z : X1 = ψ Z := by
    rw [hX1, hZ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
  set ascW : W := (((1 : ℕ).ascFactorial Dm : ℕ) : W) with hascW
  have step4 : ψ (((-1 : W) ^ Dm * ascW * π ^ (N * wB)) * (Z + π ^ M * x2)) = 0 := by
    have h1 : ψ (((-1 : W) ^ Dm * ascW * π ^ (N * wB)) * (Z + π ^ M * x2)) =
        sg * asc * p * (X1 + ε * X2) := by
      rw [map_mul, map_mul, map_mul, map_add, map_mul, map_pow, map_neg, map_one, hX1Z, hascW, map_natCast]
      rw [hx2]
    rw [h1, step3]
  have hμ' : π ^ μ = π ^ (N * wB) * π ^ N := by rw [← pow_add, hμ]; ring_nf
  rw [hψ0] at step4
  have step5 : π ^ N ∣ (-1 : W) ^ Dm * ascW * (Z + π ^ M * x2) := by
    have : π ^ (N * wB) * π ^ N ∣ π ^ (N * wB) * ((-1 : W) ^ Dm * ascW * (Z + π ^ M * x2)) := by
      rw [← hμ']
      convert step4 using 1
      ring
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ pl.hπ0)).1 this
  have step6 : π ^ M ∣ (-1 : W) ^ Dm * ascW * (Z + π ^ M * x2) := (pow_dvd_pow π hNM).trans step5
  have step7 : π ^ M ∣ (-1 : W) ^ Dm * (ascW * Z) := by
    have h1 : (-1 : W) ^ Dm * ascW * (Z + π ^ M * x2) =
        (-1 : W) ^ Dm * (ascW * Z) + π ^ M * ((-1 : W) ^ Dm * ascW * x2) := by ring
    rw [h1] at step6
    exact (dvd_add_left (dvd_mul_right _ _)).1 step6
  have hsq : ((-1 : W) ^ Dm) * ((-1 : W) ^ Dm) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have : ascW * Z = (-1 : W) ^ Dm * ((-1 : W) ^ Dm * (ascW * Z)) := by
    rw [← mul_assoc, hsq, one_mul]
  rw [this]
  exact Dvd.dvd.mul_left step7 _

end

end HT.LJ

#print axioms HT.LJ.local_ineq
