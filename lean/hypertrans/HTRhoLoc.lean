import HTRho

/-!
# Lemma 5.7 (`lem:rhopoles`): the poles of `ρ'_j` at a primitive `N`-th root of unity

`rho_local`: for `j ≤ 2N-3` the expansion of `ρ'_j` at `ζ` is `a_j(s) + s^{-1} b_j(s)`, with `b_j = 0` for
`j ≤ N-2`; and with `β(z) = ∑ b_j(0) z^j`, `F_ζ(z) = ∑_{n≤N-2} τ'_n(ζ) z^n` one has
`β(z) F_ζ(z)² ≡ β_{N-1} z^{N-1}` modulo `z^{2N-2}`, `β_{N-1}` a unit.
-/

namespace HT

open Polynomial LaurentSeries Filter

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section PA
variable {A : Type*} [CommRing A]

/-- `a(s) + s^{-1} b(s)`. -/
def PA (a b : PowerSeries A) : A⸨X⸩ :=
  HahnSeries.ofPowerSeries ℤ A a + HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ A b

lemma PA_add (a b a' b' : PowerSeries A) : PA a b + PA a' b' = PA (a + a') (b + b') := by
  simp only [PA, map_add]; ring

lemma PA_mul {a b a' b' : PowerSeries A} (h : b * b' = 0) :
    PA a b * PA a' b' = PA (a * a') (a * b' + b * a') := by
  have h1 := congrArg (HahnSeries.ofPowerSeries ℤ A) h
  rw [map_mul, map_zero] at h1
  simp only [PA, map_add, map_mul]
  linear_combination (HahnSeries.single (-1) 1 : A⸨X⸩) * HahnSeries.single (-1) 1 * h1

lemma PA_sum {ι : Type*} (s : Finset ι) (a b : ι → PowerSeries A) :
    ∑ i ∈ s, PA (a i) (b i) = PA (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  simp only [PA, map_sum, Finset.sum_add_distrib, Finset.mul_sum]

lemma PA_inj {a b a' b' : PowerSeries A} (h : PA a b = PA a' b') :
    PowerSeries.X * a + b = PowerSeries.X * a' + b' := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have h1 : (HahnSeries.single 1 1 : A⸨X⸩) * HahnSeries.single (-1) 1 = 1 := by
    rw [HahnSeries.single_mul_single]; simp
  simp only [PA] at h
  simp only [map_add, map_mul, HahnSeries.ofPowerSeries_X]
  linear_combination (HahnSeries.single 1 1 : A⸨X⸩) * h +
    (HahnSeries.ofPowerSeries ℤ A b' - HahnSeries.ofPowerSeries ℤ A b) * h1

end PA

/-- Exact expansions of rational functions are unique over a domain. -/
lemma Rel.unique {W : Type*} [CommRing W] [IsDomain W] {c : W} {g : PowerSeries W} {y y' : W⸨X⸩}
    (h : Rel (RingHom.id W) c g y) (h' : Rel (RingHom.id W) c g y') : y = y' := by
  have hne : ∀ d : W[X], IsUnit (d.coeff 0) → xpand (RingHom.id W) c d ≠ 0 := by
    intro d hd h0
    rw [xpand_eq, RingHom.comp_apply, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] at h0
    have h1 : xpandP (RingHom.id W) c d = 0 := Polynomial.coe_injective W (by simpa [xpandS] using h0)
    have h2 := xpandP_eval (RingHom.id W) c d
    rw [h1, Polynomial.eval_zero] at h2
    exact hd.ne_zero (by simpa using h2.symm)
  obtain ⟨d, n, hd, h1, h2⟩ := h
  obtain ⟨d', n', hd', h1', h2'⟩ := h'
  have h3 : d * n' = d' * n := Polynomial.coe_injective W (by
    push_cast; rw [← h1, ← h1']; ring)
  apply mul_left_cancel₀ (hne d hd)
  apply mul_left_cancel₀ (hne d' hd')
  have h4 := congrArg (xpand (RingHom.id W) c) h3
  simp only [map_mul] at h4
  rw [h2, ← h4, ← h2']; ring

section Loc
variable {W : Type*} [CommRing W] [IsDomain W]

local notation "ι" => RingHom.id W

/-- `q` as a power series in `s = q - c`. -/
abbrev qh (c : W) : PowerSeries W := PowerSeries.C c + PowerSeries.X

lemma Pol.toPA0 {c : W} {g : PowerSeries W} {h : PowerSeries W} (H : Pol ι c 0 g h) :
    Rel ι c g (PA h 0) := by
  simpa [PA, Pol] using H

lemma Pol.toPA1 {c : W} {g : PowerSeries W} {h : PowerSeries W} (H : Pol ι c 1 g h) :
    Rel ι c g (PA 0 h) := by
  simpa [PA, Pol] using H

lemma Rel.PA_unique {c : W} {g a b a' b' : PowerSeries W} (h : Rel ι c g (PA a b))
    (h' : Rel ι c g (PA a' b')) : PowerSeries.X * a + b = PowerSeries.X * a' + b' :=
  PA_inj (h.unique h')

lemma Rel.polyPA (c : W) (p : W[X]) : Rel ι c (p : PowerSeries W) (PA (xpandS ι c p) 0) :=
  (Pol.poly p).toPA0

lemma Rel.qpow (c : W) (n : ℕ) : Rel ι c (PowerSeries.X ^ n) (PA (qh c ^ n) 0) := by
  have := Rel.polyPA c (Polynomial.X ^ n)
  rwa [map_pow, xpandS_X, Polynomial.coe_pow, Polynomial.coe_X] at this

variable (B : RootPlace W W) (i : ℕ)

lemma rp_pole (j : ℕ) (hj : j + 2 < 2 * B.N i) :
    ∃ a b : PowerSeries W, (j + 1 < B.N i → b = 0) ∧ Rel ι (B.c i) (rp W j) (PA a b) := by
  have hN := B.hN i
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · refine ⟨1, 0, fun _ => rfl, ?_⟩
      rw [rp_zero]
      simpa using Rel.qpow (B.c i) 0
    · choose! a b hb hr using ih
      -- the right side of the recursion
      have h1 : Rel ι (B.c i) ((1 - PowerSeries.X) * rp W j +
          ∑ l ∈ Finset.range j, PowerSeries.X ^ (j - l + 1) * (rp W (l + 1) * rp W (j - l)))
          (PA (1 - qh (B.c i)) 0 * PA (a j) (b j) + ∑ l ∈ Finset.range j, PA (qh (B.c i) ^ (j - l + 1)) 0 *
            (PA (a (l + 1)) (b (l + 1)) * PA (a (j - l)) (b (j - l)))) := by
        refine Rel.add (Rel.mul ?_ (hr j (by omega) (by omega))) (Rel.sum _ fun l hl => ?_)
        · have := Rel.polyPA (B.c i) (1 - Polynomial.X)
          rw [map_sub, map_one, xpandS_X] at this
          simpa using this
        · have := Finset.mem_range.1 hl
          exact (Rel.qpow _ _).mul ((hr _ (by omega) (by omega)).mul (hr _ (by omega) (by omega)))
      obtain ⟨a', b', hb', he⟩ : ∃ a' b' : PowerSeries W, (j + 1 < B.N i → b' = 0) ∧
          PA (1 - qh (B.c i)) 0 * PA (a j) (b j) + ∑ l ∈ Finset.range j, PA (qh (B.c i) ^ (j - l + 1)) 0 *
            (PA (a (l + 1)) (b (l + 1)) * PA (a (j - l)) (b (j - l))) = PA a' b' := by
        have h2 : ∀ l ∈ Finset.range j, PA (qh (B.c i) ^ (j - l + 1)) 0 *
            (PA (a (l + 1)) (b (l + 1)) * PA (a (j - l)) (b (j - l))) =
            PA (qh (B.c i) ^ (j - l + 1) * (a (l + 1) * a (j - l)))
              (qh (B.c i) ^ (j - l + 1) * (a (l + 1) * b (j - l) + b (l + 1) * a (j - l))) := by
          intro l hl
          have hl := Finset.mem_range.1 hl
          rw [PA_mul, PA_mul (zero_mul _), zero_mul, add_zero]
          rcases lt_or_ge (l + 1 + 1) (B.N i) with h | h
          · rw [hb _ (by omega) (by omega) h, zero_mul]
          · rw [hb (j - l) (by omega) (by omega) (by omega), mul_zero]
        rw [Finset.sum_congr rfl h2, PA_sum, PA_mul (zero_mul _), PA_add]
        refine ⟨_, _, fun h => ?_, rfl⟩
        rw [hb j (by omega) (by omega) h, zero_mul, mul_zero, zero_add, zero_add]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hl := Finset.mem_range.1 hl
        rw [hb _ (by omega) (by omega) (by omega), hb _ (by omega) (by omega) (by omega)]
        ring
      rw [he, ← rp_rec] at h1
      have e : rp W (j + 1) = geom W (j + 2) * ((1 - PowerSeries.X ^ (j + 2)) * rp W (j + 1)) := by
        rw [← mul_assoc, mul_comm (geom _ _), one_sub_mul_geom (by omega), one_mul]
      by_cases hjN : j + 2 = B.N i
      · obtain ⟨g, -, hp, -⟩ := Pol.geom_pole (O := W) (ψ := ι) (c := B.c i) (by omega : 1 ≤ B.N i)
          (B.hc i) (B.hNu i)
        rw [hb' (by omega)] at h1
        have h3 := hp.toPA1.mul h1
        rw [PA_mul (mul_zero _), ← hjN, ← e] at h3
        exact ⟨_, _, fun h => by omega, h3⟩
      · obtain ⟨g, -, hp⟩ := Pol.geom_reg (O := W) (ψ := ι) (c := B.c i) (by omega : 1 ≤ j + 2)
          (B.hcu i (j + 2) (by
            rintro ⟨t, ht⟩
            rcases t with _ | _ | t
            · omega
            · omega
            · nlinarith))
        have h3 := hp.toPA0.mul h1
        rw [PA_mul (zero_mul _), ← e] at h3
        exact ⟨_, _, fun h => by rw [hb' (by omega)]; simp, h3⟩

/-- `τ'_n` is regular for `n ≤ N-2` and has a simple pole with unit residue for `n = N-1`. -/
lemma tau_pole (n : ℕ) (hn : n < B.N i) :
    ∃ a b : PowerSeries W, (n + 1 < B.N i → b = 0) ∧ (n + 1 = B.N i → IsUnit b) ∧
      Rel ι (B.c i) (tau W n) (PA a b) := by
  have hN := B.hN i
  obtain ⟨g, hg, hp⟩ := B.qinv i n (by omega)
  obtain ⟨g', hg', hp'⟩ := B.qinv i (n + 1) (by omega)
  have h1 := (Pol.poly (ψ := ι) (c := B.c i)
    ((-1) ^ n * (1 - Polynomial.X) ^ (n + 1) * Polynomial.X ^ (n * (n - 1) / 2))).mul (hp.mul hp')
  rw [if_pos hn] at h1
  have e : tau W n = (((-1) ^ n * (1 - Polynomial.X) ^ (n + 1) * Polynomial.X ^ (n * (n - 1) / 2) :
      W[X]) : PowerSeries W) * (qinv W n * qinv W (n + 1)) := by simp [tau]
  by_cases h : n + 1 < B.N i
  · rw [if_pos h, ← e] at h1
    exact ⟨_, _, fun _ => rfl, fun h' => by omega, h1.toPA0⟩
  · rw [if_neg h, ← e] at h1
    refine ⟨_, _, fun h' => absurd h' h, fun _ => ?_, h1.toPA1⟩
    refine IsUnit.mul ?_ (hg.mul hg')
    simp only [map_mul, map_pow, map_sub, map_neg, map_one, xpandS_X]
    refine ((isUnit_one.neg.pow _).mul (IsUnit.pow _ ?_)).mul ((B.isUnit_x i).pow _)
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have := B.hcu i 1 (fun h => by have := Nat.dvd_one.1 h; omega)
    simpa using this

end Loc

end

end HT

#print axioms HT.rp_pole
#print axioms HT.tau_pole
