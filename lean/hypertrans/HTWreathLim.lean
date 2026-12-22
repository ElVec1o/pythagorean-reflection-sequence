import HTWreathVal

/-!
# Generic nonvanishing of the residues, and Theorem 5.11 at a place, for the even part
-/

namespace HT

open LaurentSeries Filter Polynomial

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {W : Type*} [CommRing W]

/-- Forget the first points. -/
def RootPlace.shift {O V : Type*} [CommRing O] [CommRing V] [Algebra O V] (B : RootPlace O V) (i₀ : ℕ) :
    RootPlace O V :=
  { B with
    N := fun i => B.N (i + i₀)
    c := fun i => B.c (i + i₀)
    hN := fun i => by have := B.hN (i + i₀); omega
    hodd := fun i => B.hodd _
    hc := fun i => B.hc _
    hNu := fun i => B.hNu _
    hcu := fun i j h => B.hcu _ j h
    hdist := fun i j h => B.hdist _ _ (by omega) }

lemma Exp.lower {b b' c : W} (h : b' ∣ b) {f : PowerSeries W} {z : PowerSeries W}
    (H : Exp b c f (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ b) z))) :
    Exp b' c f (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ b') z)) := by
  obtain ⟨ρ, h1, h2⟩ := H
  have hle : Ideal.span {b} ≤ Ideal.span {b'} := Ideal.span_singleton_le_span_singleton.2 h
  have h3 := h2.map (Ideal.Quotient.factor hle)
  refine ⟨ρ, (map_dvd PowerSeries.C h).trans h1, ?_⟩
  convert h3 using 1
  ext n
  rw [HahnSeries.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · exact (map_zero _).symm
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_map]; rfl

/-- The value at `c` of a function with a regular expansion. -/
lemma Exp.value [IsDomain W] {b c : W} [Nontrivial (Quo b)] (hA : ∀ x : Quo b, IsUnit x ∨ IsNilpotent x)
    {f z : PowerSeries W} (H : Exp b c f (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ b) z)))
    {d n : W[X]} (h : PowerSeries.C b ∣ (d : PowerSeries W) * f - n) :
    b ∣ d.eval c * PowerSeries.constantCoeff z - n.eval c := by
  have h1 := (Exp.poly (b := b) (c := c) d).mul H
  have h2 := (Exp.poly (b := b) (c := c) n).congr h
  have h3 := Exp.unique hA h1 h2
  rw [xpand_eq, RingHom.comp_apply, RingHom.comp_apply, ← map_mul] at h3
  have h4 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h3)
  rw [map_mul, xpandS_constantCoeff, xpandS_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.eval₂_hom,
    Polynomial.eval₂_hom, ← map_mul, ← sub_eq_zero, ← map_sub] at h4
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h4)

lemma RootPlace.exists_pow_unit [IsDomain W] (B : RootPlace W W) {x : W} {a : ℕ} (h : ¬ B.π ^ (a + 1) ∣ x) :
    ∃ m ≤ a, ∃ u, IsUnit u ∧ x = B.π ^ m * u := by
  induction a generalizing x with
  | zero => exact ⟨0, le_rfl, x, (B.isUnit_iff x).2 (by simpa using h), by simp⟩
  | succ a ih =>
    by_cases h0 : B.π ∣ x
    · obtain ⟨y, rfl⟩ := h0
      obtain ⟨m, hm, u, hu, rfl⟩ := ih (x := y) (fun h' => h (by rw [pow_succ']; exact mul_dvd_mul_left _ h'))
      exact ⟨m + 1, by omega, u, hu, by ring⟩
    · exact ⟨0, by omega, x, (B.isUnit_iff x).2 h0, by simp⟩

/-- The residue data of the previous file at one point of a place. -/
lemma wreath_point [IsDomain W] (B : RootPlace W W) {k u : W} {e : ℕ} (hk : k = B.π ^ e * u)
    (he : 1 ≤ e) (i : ℕ) : ∃ (Y : (Quo (B.π ^ (2 * (e * (B.N i - 1)))))⸨X⸩) (Z0 Z1 : PowerSeries W) (β : W),
    IsUnit β ∧ Exp (B.π ^ (2 * (e * (B.N i - 1)))) (B.c i) (evenPart (UUcl k)) Y ∧
    (∀ j : ℕ, 1 < j → Y.coeff (-(j : ℤ)) = 0) ∧
    Y.coeff (-1) = mkQ _ (k ^ (B.N i - 1) * (β * (B.c i ^ (B.N i - 1) * PowerSeries.constantCoeff Z0 +
      B.c i ^ ((B.N i - 1) / 2) * PowerSeries.constantCoeff Z1))) ∧
    Exp (B.π ^ (e * (B.N i - 1))) (B.c i) (evenPart (Xi0 k))
      (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ _) Z0)) ∧
    Exp (B.π ^ (e * (B.N i - 1))) (B.c i) (evenPart (Xi1 k))
      (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ _) Z1)) := by
  have hN := B.hN i
  obtain ⟨m, hm⟩ := B.hodd i
  obtain ⟨a, g, T, β, hg, hrel, hT, ha0, hT0, hβ, hres⟩ := rho_local B i
  set n := B.N i - 1 with hn
  have hπk : B.π ∣ k := hk ▸ (dvd_pow_self _ (by omega)).mul_right _
  have hkn : B.π ^ (e * n) ∣ k ^ n := by rw [hk, mul_pow, ← pow_mul]; exact dvd_mul_right _ _
  have hk2 : B.π ^ (2 * (e * n)) ∣ k ^ (2 * n) := by
    rw [hk, mul_pow, ← pow_mul, show e * (2 * n) = 2 * (e * n) by ring]; exact dvd_mul_right _ _
  have hc : IsUnit (1 - B.c i) := by
    simpa using B.hcu i 1 (fun h => by have := Nat.dvd_one.1 h; omega)
  obtain ⟨R⟩ := RegData.exists B (c := B.c i) (k := k) hc hπk (L := 2 * n) (by omega) ha0 hT0
  have hen : e * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have n1 := B.quo_nontrivial (M := 2 * (e * n)) (by omega)
  have n2 := B.quo_nontrivial (M := e * n) hen
  have h1 := loc_full R (B.quo_unit_or_nilp _) (B.isUnit_of_congr (by omega)) hk2
    (coeff_kill fun j hj => hg j (by omega)) (fun j hj => hrel j (by omega))
  obtain ⟨h2, h3⟩ := loc_reg R (B.quo_unit_or_nilp _) (B.isUnit_of_congr hen) hkn
    (fun j hj => hg j (by omega)) (fun j hj => hrel j (by omega)) (fun j hj => hT j (by omega))
  obtain ⟨h4, h5⟩ := coeff_iota (redh (B.π ^ (2 * (e * n))) (B.c i) R.xf)
    (redh (B.π ^ (2 * (e * n))) (B.c i) (R.xr * SS (B.c i) k 2 (2 * n) g + R.xo * SS (B.c i) k 1 (2 * n) g))
  refine ⟨_, _, _, β, hβ, h1.1, h4, h5.trans (residue_value R hk2 ⟨m, by omega⟩ (fun j hj => ?_) (by omega)),
    h2.1, h3.1⟩
  rw [hres j (by omega)]
  congr 1
  exact propext (by omega)

lemma Xi1_ne [IsDomain W] [CharZero W] {k : W} (hk : k ≠ 0) : evenPart (Xi1 k) ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [evenPart, PowerSeries.coeff_mk, mul_one, Xi1_coeff, map_zero] at h1
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hk) h1

/-- A power of `π` that does not divide the residues, for all large `i`. -/
lemma eventually_not_dvd [IsDomain W] (B : RootPlace W W) {F0 F1 : PowerSeries W} (hF : F1 ≠ 0)
    (M : ℕ → ℕ) (hM : ∀ m, ∃ i₀, ∀ i ≥ i₀, m ≤ M i) (Z0 Z1 : ℕ → PowerSeries W)
    (h0 : ∀ i, Exp (B.π ^ M i) (B.c i) F0 (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ _) (Z0 i))))
    (h1 : ∀ i, Exp (B.π ^ M i) (B.c i) F1 (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ _) (Z1 i))))
    (ξ : ℕ → W) (hξ : ∀ i, ξ i ^ 2 = B.c i) :
    ∃ a, ∀ᶠ i in atTop, ¬ B.π ^ (a + 1) ∣ PowerSeries.constantCoeff (Z0 i) +
      ξ i * PowerSeries.constantCoeff (Z1 i) := by
  classical
  have hπ0 : B.π ≠ 0 := fun h => by
    have := B.hN 0
    have h2 := B.hπ
    rw [h, map_zero, B.v.map_zero] at h2
    exact absurd h2 (by simp)
  have hex : ∃ m, ¬ (PowerSeries.C (B.π ^ m) ∣ F0 ∧ PowerSeries.C (B.π ^ m) ∣ F1) := by
    by_contra hcon
    push Not at hcon
    refine hF (PowerSeries.ext fun j => B.hsep _ fun m => ?_)
    obtain ⟨z, hz⟩ := (hcon m).2
    exact ⟨PowerSeries.coeff j z, by rw [hz, PowerSeries.coeff_C_mul]⟩
  obtain ⟨a, ha, hmin⟩ : ∃ a, ¬ (PowerSeries.C (B.π ^ (a + 1)) ∣ F0 ∧ PowerSeries.C (B.π ^ (a + 1)) ∣ F1) ∧
      (PowerSeries.C (B.π ^ a) ∣ F0 ∧ PowerSeries.C (B.π ^ a) ∣ F1) := by
    have h2 := Nat.find_spec hex
    have h3 : Nat.find hex ≠ 0 := fun h => by rw [h] at h2; simp at h2
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h3
    refine ⟨a, by rw [ha] at h2; exact h2, ?_⟩
    have := Nat.find_min hex (m := a) (by omega)
    push Not at this
    tauto
  obtain ⟨i₀, hi₀⟩ := hM (a + 1)
  have hdvd : ∀ i ≥ i₀, B.π ^ (a + 1) ∣ B.π ^ M i := fun i hi => pow_dvd_pow _ (hi₀ i hi)
  -- one rational function modulo `π^{a+1}` for all points
  have hrat : ∀ (F : PowerSeries W) (Z : ℕ → PowerSeries W), PowerSeries.C (B.π ^ a) ∣ F →
      (∀ i, Exp (B.π ^ M i) (B.c i) F (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (mkQ _) (Z i)))) →
      ∃ d n : W[X], IsUnit (d.coeff 0) ∧ PowerSeries.C (B.π ^ (a + 1)) ∣ (d : PowerSeries W) * F - n := by
    intro F Z _ hZ
    obtain ⟨ρ, h2, d, n, hd, h3, -⟩ := hZ i₀
    refine ⟨d, n, hd, ?_⟩
    rw [← h3, ← mul_sub]
    exact (((map_dvd PowerSeries.C (hdvd i₀ le_rfl))).trans h2).mul_left _
  obtain ⟨d0, n0, hd0, hn0⟩ := hrat F0 Z0 hmin.1 h0
  obtain ⟨d1, n1, hd1, hn1⟩ := hrat F1 Z1 hmin.2 h1
  have hcont : ∀ (F : PowerSeries W) (d n : W[X]), PowerSeries.C (B.π ^ a) ∣ F →
      PowerSeries.C (B.π ^ (a + 1)) ∣ (d : PowerSeries W) * F - n → ∃ n' : W[X], n = C (B.π ^ a) * n' := by
    intro F d n h2 h3
    have h4 : PowerSeries.C (B.π ^ a) ∣ (n : PowerSeries W) := by
      have := (h2.mul_left (d : PowerSeries W)).sub
        ((map_dvd PowerSeries.C (pow_dvd_pow B.π (Nat.le_succ a))).trans h3)
      simpa using this
    obtain ⟨z, hz⟩ := h4
    refine (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun j => ⟨PowerSeries.coeff j z, ?_⟩
    rw [← Polynomial.coeff_coe, hz, PowerSeries.coeff_C_mul]
  obtain ⟨p0, hp0⟩ := hcont F0 d0 n0 hmin.1 hn0
  obtain ⟨p1, hp1⟩ := hcont F1 d1 n1 hmin.2 hn1
  set P : W[X] := expand W 2 (p0 * d1) + X * expand W 2 (p1 * d0) with hP
  have hPn : ¬ C B.π ∣ P := by
    intro h
    rw [Polynomial.C_dvd_iff_dvd_coeff] at h
    have hsplit : ∀ {F : PowerSeries W} {d n p e : W[X]}, IsUnit (d.coeff 0) → IsUnit (e.coeff 0) →
        PowerSeries.C (B.π ^ (a + 1)) ∣ (d : PowerSeries W) * F - n → n = C (B.π ^ a) * p →
        (∀ j, B.π ∣ (p * e).coeff j) → PowerSeries.C (B.π ^ (a + 1)) ∣ F := by
      intro F d n p e hd he h2 h3 h4
      obtain ⟨w, hw⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 h4
      have hu : IsUnit ((d : PowerSeries W) * e) := by
        refine IsUnit.mul ?_ ?_ <;> rw [PowerSeries.isUnit_iff_constantCoeff] <;>
          simpa [← Polynomial.coeff_zero_eq_eval_zero]
      refine (hu.dvd_mul_left).1 ?_
      have h5 : (d : PowerSeries W) * e * F = (d * F - n) * e + PowerSeries.C (B.π ^ (a + 1)) * w := by
        have h6 : (n : PowerSeries W) * e = PowerSeries.C (B.π ^ (a + 1)) * w := by
          rw [h3, ← Polynomial.coe_mul, mul_assoc, hw, ← mul_assoc, ← C_mul, ← pow_succ, Polynomial.coe_mul,
            Polynomial.coe_C]
        linear_combination h6
      rw [h5]
      exact (h2.mul_right _).add (dvd_mul_right _ _)
    refine ha ⟨hsplit hd0 hd1 hn0 hp0 fun j => ?_, hsplit hd1 hd0 hn1 hp1 fun j => ?_⟩
    · have := h (2 * j)
      rw [hP, coeff_add, mul_comm 2 j, coeff_expand_mul two_pos] at this
      rcases j with _ | j
      · simpa using this
      · rw [show (j + 1) * 2 = (j * 2 + 1) + 1 by ring, coeff_X_mul, coeff_expand two_pos,
          if_neg (by omega), add_zero] at this
        exact this
    · have := h (2 * j + 1)
      rw [hP, coeff_add, coeff_X_mul, mul_comm 2 j, coeff_expand_mul two_pos, coeff_expand two_pos,
        if_neg (by omega), zero_add] at this
      exact this
  have hdist : ∀ i j, i ≠ j → B.v (ξ i - ξ j) = 0 := by
    intro i j hij
    have h2 := B.hdist i j hij
    rw [← hξ, ← hξ, sq_sub_sq, B.v.map_mul] at h2
    refine le_antisymm ?_ (B.hv _)
    rw [← h2]; exact le_add_of_nonneg_left (B.hv _)
  have hev := eventually_unit_value B.π B.v B.hv B.hred hPn hdist
  refine ⟨a, ?_⟩
  filter_upwards [hev, eventually_ge_atTop i₀] with i hi hii h
  have n1' := B.quo_nontrivial (M := a + 1) (by omega)
  have e0 := Exp.value (B.quo_unit_or_nilp _) (Exp.lower (hdvd i hii) (h0 i)) hn0
  have e1 := Exp.value (B.quo_unit_or_nilp _) (Exp.lower (hdvd i hii) (h1 i)) hn1
  have hPv : P.eval (ξ i) = p0.eval (B.c i) * d1.eval (B.c i) + ξ i * (p1.eval (B.c i) * d0.eval (B.c i)) := by
    simp [hP, expand_eval, hξ]
  have h5 : B.π ^ (a + 1) ∣ B.π ^ a * P.eval (ξ i) := by
    have h6 := ((h.mul_left (d0.eval (B.c i) * d1.eval (B.c i))).sub (e0.mul_left (d1.eval (B.c i)))).sub
      (e1.mul_left (ξ i * d0.eval (B.c i)))
    rw [hp0, hp1] at h6
    rw [hPv]
    convert h6 using 1
    simp only [eval_mul, eval_C]
    ring
  rw [pow_succ] at h5
  have h7 := (mul_dvd_mul_iff_left (pow_ne_zero a hπ0)).1 h5
  refine (B.isUnit_iff (P.eval (ξ i))).1 (B.hunit _ ?_) h7
  simpa [Polynomial.eval₂_eq_eval_map] using hi

/-- **Theorem 5.11 at a place**, for the even part of the closed form. -/
theorem wreath_place [IsDomain W] [CharZero W] (B : RootPlace W W) {k u : W} {e : ℕ}
    (hk : k = B.π ^ e * u) (hu : IsUnit u) (he : 1 ≤ e) (hk0 : k ≠ 0) :
    Hypertranscendental (evenPart (UUcl k)) := by
  choose Y Z0 Z1 β hβ hY h2 h1 hZ0 hZ1 using wreath_point B hk he
  let ξ : ℕ → W := fun i => B.c i ^ ((B.N i + 1) / 2)
  have hξ : ∀ i, ξ i ^ 2 = B.c i := by
    intro i
    obtain ⟨m, hm⟩ := B.hodd i
    simp only [ξ]
    rw [← pow_mul, show (B.N i + 1) / 2 * 2 = B.N i + 1 by omega, pow_succ, B.hc, one_mul]
  have hξ2 : ∀ i, B.c i ^ ((B.N i - 1) / 2) = B.c i ^ (B.N i - 1) * ξ i := by
    intro i
    obtain ⟨m, hm⟩ := B.hodd i
    simp only [ξ]
    rw [← pow_add, show B.N i - 1 + (B.N i + 1) / 2 = (B.N i - 1) / 2 + B.N i by omega, pow_add, B.hc,
      mul_one]
  have hlarge : ∀ i, i + 2 ≤ e * (B.N i - 1) := fun i => by
    have := B.hN i
    have h3 := Nat.mul_le_mul_right (B.N i - 1) he
    omega
  obtain ⟨a, ha⟩ := eventually_not_dvd B (Xi1_ne hk0) (fun i => e * (B.N i - 1))
    (fun m => ⟨m, fun i hi => by have := hlarge i; beta_reduce; omega⟩) Z0 Z1 hZ0 hZ1 ξ hξ
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (ha.and (eventually_ge_atTop a))
  have hV : ∀ i, ∃ m ≤ a, ∃ w, IsUnit w ∧ (Y (i + i₀)).coeff (-1) =
      mkQ _ (B.π ^ (e * (B.N (i + i₀) - 1) + m) * w) := by
    intro i
    obtain ⟨m, hm, w, hw, hw2⟩ := B.exists_pow_unit (hi₀ (i + i₀) (by omega)).1
    refine ⟨m, hm, u ^ (B.N (i + i₀) - 1) * β (i + i₀) * B.c (i + i₀) ^ (B.N (i + i₀) - 1) * w,
      (((hu.pow _).mul (hβ _)).mul ((B.isUnit_c _).pow _)).mul hw, ?_⟩
    rw [h1, hξ2]
    congr 1
    rw [mul_assoc (B.c _ ^ _) (ξ _), ← mul_add, hw2]
    nth_rewrite 1 [hk]
    rw [mul_pow, ← pow_mul, pow_add]
    ring
  choose m hm w hw hw2 using hV
  refine criterion_simple (B.shift i₀) _ (fun i => 2 * (e * (B.N (i + i₀) - 1)))
    (fun i => e * (B.N (i + i₀) - 1) + m i) (fun i => Y (i + i₀)) (fun i => hY _) (fun i => h2 _)
    (fun i => ⟨w i, hw i, hw2 i⟩) (fun i => ?_) ?_ ?_
  · have := hlarge (i + i₀)
    have := (hi₀ (i + i₀) (by omega)).2
    have := hm i
    beta_reduce
    omega
  · refine tendsto_atTop_mono (fun i => ?_) tendsto_id
    have := hlarge (i + i₀)
    simp only [id]; omega
  · refine tendsto_atTop_mono (f := fun i => i - a) (fun i => ?_) (tendsto_sub_atTop_nat a)
    have := hlarge (i + i₀)
    have := hm i
    beta_reduce
    omega

end

end HT
#print axioms HT.wreath_place
