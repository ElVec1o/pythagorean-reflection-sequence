import HTField

/-!
# HTUN9: the Lambert series with `k^j`: `∑_{k≥1} k^j a^k q^k/(1-q^k)` is hypertranscendental

For `j = 0` this is `HT.lambert`.  The proof is that of `HT.lambert_place` with the regular and polar terms
multiplied by the constant `k^j`; at the pole `k = N` the factor `N^j` is a unit since `N` is.
-/

namespace HT.UN

open PowerSeries

noncomputable section

/-- `∑_{n≥1} (∑_{d ∣ n} d^j a^d) q^n = ∑_{k≥1} k^j a^k q^k/(1-q^k)`. -/
def lambertJ {R : Type*} [CommRing R] (j : ℕ) (a : R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d : R) ^ j * a ^ d

theorem lambertJ_zero {R : Type*} [CommRing R] (a : R) : lambertJ 0 a = HT.lambert a := by
  ext n; simp [lambertJ, HT.lambert]

theorem map_lambertJ {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (j : ℕ) (a : R) :
    PowerSeries.map i (lambertJ j a) = lambertJ j (i a) := by
  ext n
  simp [lambertJ, PowerSeries.coeff_map, map_sum]

theorem lambertJ_eq_qsum {R : Type*} [CommRing R] (j : ℕ) (a : R) : lambertJ j a =
    HT.qsum fun k => PowerSeries.C (a ^ k) * (PowerSeries.C ((k : R) ^ j) *
      (if k = 0 then 0 else PowerSeries.X ^ k * HT.geom R k)) := by
  ext n
  rw [lambertJ, PowerSeries.coeff_mk, HT.qsum, PowerSeries.coeff_mk, map_sum]
  have h : ∀ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.C (a ^ k) *
      (PowerSeries.C ((k : R) ^ j) * (if k = 0 then 0 else PowerSeries.X ^ k * HT.geom R k))) =
      if k ∈ n.divisors then (k : R) ^ j * a ^ k else 0 := by
    intro k _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    by_cases h0 : k = 0
    · simp [h0]
    · have h1 : PowerSeries.X ^ k * HT.geom R k = HT.geomS R k := by
        rw [← HT.one_sub_mul_geomS (by omega : 1 ≤ k), mul_right_comm, HT.one_sub_mul_geom (by omega),
          one_mul]
      rw [if_neg h0, h1, HT.geomS, PowerSeries.coeff_mk]
      split_ifs <;> simp [mul_comm]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨Nat.lt_succ_of_le (Nat.divisor_le h), h⟩, fun h => h.2⟩

section Place
variable {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]

theorem lambertJ_place [IsDomain O] [CharZero O] (B : HT.RootPlace O V) (j : ℕ) (l u : O) (e' : ℕ)
    (hu : IsUnit u) (he' : 1 ≤ e') (hl : l = u * B.π ^ e') :
    HT.Hypertranscendental (lambertJ j l) := by
  rw [lambertJ_eq_qsum]
  refine HT.propB B l u e' hu he' hl _ _
    (fun L => HT.qsum_C_dvd (fun k => ?_) l L) 1 B.N (fun i => 2 * B.N i)
    (fun i => ?_) B.tendsto_N (Filter.tendsto_atTop_mono (fun i => ?_) B.tendsto_N) ?_ ?_
  · split_ifs
    · simp
    · exact (dvd_mul_right _ _).mul_left _
  · have := B.hN i; show B.N i < 2 * B.N i; omega
  · show B.N i ≤ 2 * B.N i - B.N i; omega
  · intro i k hk
    by_cases h0 : k = 0
    · rw [if_pos h0]
      exact ⟨_, by simpa using HT.Pol.poly (ψ := algebraMap O V) (c := B.c i) 0⟩
    · obtain ⟨g, -, hp⟩ := HT.Pol.geom_reg (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ k) (B.hcu i k fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      have h1 := (HT.Pol.poly (ψ := algebraMap O V) (c := B.c i) (Polynomial.X ^ k)).mul hp
      have h2 := (HT.Pol.poly (ψ := algebraMap O V) (c := B.c i)
        (Polynomial.C ((k : O) ^ j))).mul h1
      rw [Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C] at h2
      rw [if_neg h0]
      exact ⟨_, h2⟩
  · intro i k h1 h2
    have hN := B.hN i
    rw [if_neg (by omega)]
    have hX := HT.Pol.poly (ψ := algebraMap O V) (c := B.c i) (Polynomial.X ^ k)
    rw [Polynomial.coe_pow, Polynomial.coe_X, map_pow, HT.xpandS_X] at hX
    have hK := HT.Pol.poly (ψ := algebraMap O V) (c := B.c i) (Polynomial.C ((k : O) ^ j))
    rw [Polynomial.coe_C] at hK
    by_cases h : k = B.N i
    · obtain ⟨g', hg', hp', -⟩ := HT.Pol.geom_pole (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ B.N i) (B.hc i) (B.hNu i)
      have h3 := hK.mul (hX.mul (h ▸ hp'))
      rw [zero_add, zero_add] at h3
      refine ⟨_, h3, fun _ => ⟨0, one_pos, ?_⟩⟩
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      have hkj : IsUnit (algebraMap O V ((k : O) ^ j)) := by
        rw [map_pow, map_natCast, h]
        exact (B.hNu i).pow j
      have hxs : PowerSeries.constantCoeff (HT.xpandS (algebraMap O V) (B.c i)
          (Polynomial.C ((k : O) ^ j))) = algebraMap O V ((k : O) ^ j) := by
        generalize ((k : O) ^ j) = x
        have e : HT.xpandP (algebraMap O V) (B.c i) (Polynomial.C x) =
            Polynomial.C (algebraMap O V x) := Polynomial.eval₂_C _ _
        rw [HT.xpandS, RingHom.comp_apply, e]
        simp
      rw [map_mul, map_mul, hxs]
      refine hkj.mul ?_
      rw [map_pow]
      exact (PowerSeries.isUnit_iff_constantCoeff.1 (B.isUnit_x i)).pow _ |>.mul
        (PowerSeries.isUnit_iff_constantCoeff.1 hg')
    · obtain ⟨g, -, hp⟩ := HT.Pol.geom_reg (O := O) (ψ := algebraMap O V) (c := B.c i)
        (by omega : 1 ≤ k) (B.hcu i k (by
          rintro ⟨t, ht⟩
          rcases t with _ | _ | t
          · omega
          · omega
          · nlinarith))
      have h3 := (hK.mul (hX.mul hp)).weaken 1
      rw [zero_add, zero_add, zero_add] at h3
      exact ⟨_, h3, fun h' => absurd h' h⟩

end Place

section Field
variable {L : Type} [Field L] [CharZero L]

/-- `∑ k^j a^k q^k/(1-q^k)` for good parameters. -/
theorem lambertJ_ht (j : ℕ) (a : L) (ha : HT.GoodParam a) :
    HT.Hypertranscendental (lambertJ j a) := by
  refine HT.of_places (fun {R} _ l => lambertJ j l) (fun i l => map_lambertJ i j l) ?_ a ha
  intro W _ _ _ _ B l h0 h1
  obtain ⟨u, e', hu, he', hl⟩ := B.exists_eq h0 h1
  exact lambertJ_place B j l u e' hu he' hl

end Field

end

end HT.UN

#print axioms HT.UN.lambertJ_ht
