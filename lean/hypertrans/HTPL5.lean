import HTPL4

/-!
# HTPL5: a `RootPlace` from a `p`-adic embedding of a number field

For `τ : F →ₐ[ℚ] PadicAlgCl p`, `F` finite over `ℚ`, the base is `O = NV τ = {y | ‖τ y‖ ≤ 1}` (a discrete
valuation ring, ramified or not) and the point ring is the full ring of integers `V = NV id` of
`PadicAlgCl p`, which carries roots of unity of every order prime to `p`.  Every `b ∈ F` with
`0 < ‖τ b‖ < 1` is `u π ^ e`, `u` a unit of `O`, `e ≥ 1`, for the `RootPlace` constructed here.
-/

namespace HT.PL

open Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
  (τ : F →ₐ[ℚ] PadicAlgCl p)

instance instAlgebraNV : Algebra (NV τ.toRingHom) (NV (RingHom.id (PadicAlgCl p))) :=
  (NVhom τ.toRingHom).toAlgebra

theorem algebraMap_NV_coe (x : NV τ.toRingHom) :
    ((algebraMap (NV τ.toRingHom) (NV (RingHom.id (PadicAlgCl p))) x : _) : PadicAlgCl p) = τ x :=
  rfl

theorem exists_place_padic {b : F} (hb0 : b ≠ 0) (hb1 : ‖τ b‖ < 1) :
    ∃ (B : RootPlace (NV τ.toRingHom) (NV (RingHom.id (PadicAlgCl p)))) (l u : NV τ.toRingHom)
      (e : ℕ), (l : F) = b ∧ IsUnit u ∧ 1 ≤ e ∧ l = u * B.π ^ e := by
  classical
  have hbpos : 0 < ord τ b := (norm_lt_one_iff_ord τ hb0).1 hb1
  have hS : ∃ m : ℕ, 0 < m ∧ ∃ y : F, y ≠ 0 ∧ ord τ y = m :=
    ⟨(ord τ b).toNat, by omega, b, hb0, by omega⟩
  set m₀ := Nat.find hS with hm₀def
  obtain ⟨hm₀pos, π₀, hπ0, hπord⟩ := Nat.find_spec hS
  have hmin : ∀ y : F, y ≠ 0 → 0 < ord τ y → (m₀ : ℤ) ≤ ord τ y := fun y hy hpos => by
    have h := Nat.find_min' hS (m := (ord τ y).toNat) ⟨by omega, y, hy, by omega⟩
    omega
  have hπn : ‖τ π₀‖ < 1 := (norm_lt_one_iff_ord τ hπ0).2 (by omega)
  have hτπ : τ π₀ ≠ 0 := by simpa using hπ0
  have hτπpos : 0 < ‖τ π₀‖ := norm_pos_iff.2 hτπ
  set s : ℝ := -Real.log ‖τ π₀‖ with hsdef
  have hs : 0 < s := by
    have := Real.log_neg hτπpos hπn
    rw [hsdef]; linarith
  let πO : NV τ.toRingHom := ⟨π₀, hπn.le⟩
  have hπO : ((πO : NV τ.toRingHom) : F) = π₀ := rfl
  -- membership in `O` via `ord`
  have memO : ∀ y : F, y ≠ 0 → 0 ≤ ord τ y → y ∈ NV τ.toRingHom := fun y hy h =>
    (norm_le_one_iff_ord τ hy).2 h
  -- the points
  let N : ℕ → ℕ := fun i => 2 * (p * (i + 1)) + 1
  have hp2 := (Fact.out : p.Prime).two_le
  have hNi : ∀ i, i + 3 ≤ N i := fun i => by simp only [N]; nlinarith
  have hNp : ∀ i, ¬ p ∣ N i := fun i h => by
    have := (Nat.dvd_add_right ((dvd_mul_right p (i + 1)).mul_left 2)).1 h
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 this)
  have hNinj : Function.Injective N := fun i j h => by
    simp only [N] at h
    have := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Nat.eq_of_mul_eq_mul_left two_pos
      (Nat.add_right_cancel h))
    omega
  have hroot : ∀ i, ∃ c : NV (RingHom.id (PadicAlgCl p)), c ^ N i = 1 ∧ ∀ j, c ^ j = 1 → N i ∣ j :=
    fun i => exists_prim_root p (hNp i)
  choose c hc hprim using hroot
  have hNu : ∀ i, IsUnit ((N i : ℕ) : NV (RingHom.id (PadicAlgCl p))) := fun i => by
    rw [isUnit_NV]
    have : ((((N i : ℕ) : NV (RingHom.id (PadicAlgCl p))) : PadicAlgCl p)) = ((N i : ℕ) : PadicAlgCl p) :=
      rfl
    simp only [RingHom.id_apply, this]
    exact norm_natCast_eq_one' p (hNp i)
  -- discreteness
  have hsep : ∀ x : NV τ.toRingHom, (∀ n : ℕ, πO ^ n ∣ x) → x = 0 := by
    intro x hx
    by_contra hx0
    have hxF : (x : F) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hxo : 0 ≤ ord τ (x : F) := (norm_le_one_iff_ord τ hxF).1 x.2
    obtain ⟨w, hw⟩ := hx ((ord τ (x : F)).toNat + 1)
    have hwF : (x : F) = π₀ ^ ((ord τ (x : F)).toNat + 1) * (w : F) := by
      have e1 : (((πO ^ ((ord τ (x : F)).toNat + 1) * w : NV τ.toRingHom)) : F) =
          π₀ ^ ((ord τ (x : F)).toNat + 1) * (w : F) := by push_cast; rfl
      exact (congrArg (fun z : NV τ.toRingHom => (z : F)) hw).trans e1
    have hw0 : (w : F) ≠ 0 := fun h => hxF (by rw [hwF, h, mul_zero])
    have hwo : 0 ≤ ord τ (w : F) := (norm_le_one_iff_ord τ hw0).1 w.2
    have := ord_mul τ (pow_ne_zero ((ord τ (x : F)).toNat + 1) hπ0) hw0
    rw [← hwF, ord_pow τ hπ0, hπord] at this
    have hm : (1 : ℤ) ≤ m₀ := by exact_mod_cast hm₀pos
    have ht := Int.self_le_toNat (ord τ (x : F))
    have h1 : (((ord τ (x : F)).toNat : ℤ) + 1) ≤ (((ord τ (x : F)).toNat : ℤ) + 1) * m₀ :=
      le_mul_of_one_le_right (by positivity) hm
    push_cast at this
    linarith
  have hred : ∀ x : NV τ.toRingHom, 0 < addVal s hs (algebraMap (NV τ.toRingHom) (NV (RingHom.id (PadicAlgCl p))) x) → πO ∣ x := by
    intro x hx
    by_cases hx0 : (x : F) = 0
    · have : x = 0 := Subtype.ext hx0
      rw [this]; exact dvd_zero _
    · have hτx : τ x ≠ 0 := by simpa using hx0
      rw [addVal_apply] at hx
      simp only [logv, algebraMap_NV_coe, hτx, if_false] at hx
      have h1 : 0 < -Real.log ‖τ (x : F)‖ / s := by exact_mod_cast hx
      have h2 : Real.log ‖τ (x : F)‖ < 0 := by
        have := (div_pos_iff_of_pos_right hs).1 h1
        linarith
      have h3 : ‖τ (x : F)‖ < 1 := (Real.log_neg_iff (norm_pos_iff.2 hτx)).1 h2
      have h4 : 0 < ord τ (x : F) := (norm_lt_one_iff_ord τ hx0).1 h3
      have h5 := hmin _ hx0 h4
      have hq0 : (x : F) / π₀ ≠ 0 := div_ne_zero hx0 hπ0
      have hqo : 0 ≤ ord τ ((x : F) / π₀) := by
        rw [div_eq_mul_inv, ord_mul τ hx0 (inv_ne_zero hπ0), ord_inv τ hπ0, hπord]; omega
      refine ⟨⟨(x : F) / π₀, memO _ hq0 hqo⟩, Subtype.ext ?_⟩
      change (x : F) = π₀ * ((x : F) / π₀)
      field_simp
  have hπv : addVal s hs (algebraMap (NV τ.toRingHom) (NV (RingHom.id (PadicAlgCl p))) πO) = 1 := by
    rw [addVal_apply]
    simp only [logv, algebraMap_NV_coe]
    rw [if_neg (show τ (πO : F) ≠ 0 from hτπ)]
    change ((-Real.log ‖τ π₀‖ / s : ℝ) : WithTop ℝ) = 1
    rw [← WithTop.coe_one, WithTop.coe_inj]
    exact div_self hs.ne'
  have hunit : ∀ x : NV (RingHom.id (PadicAlgCl p)), addVal s hs x = 0 → IsUnit x := fun x hx => by
    rw [addVal_eq_zero_iff] at hx
    exact (isUnit_NV x).2 hx
  let B : RootPlace (NV τ.toRingHom) (NV (RingHom.id (PadicAlgCl p))) :=
    RootPlace.ofPrimitiveRoots πO hsep (addVal s hs) (addVal_nonneg s hs) hunit hπv hred N c hNi
      (fun i => ⟨p * (i + 1), rfl⟩) hNinj hNu hc hprim
  have hBπ : B.π = πO := rfl
  -- the factorization of `b`
  set m : ℕ := (ord τ b).toNat with hmdef
  have hmo : ord τ b = m := by omega
  set e : ℕ := m / m₀ with hedef
  set r : ℕ := m % m₀ with hrdef
  have hmer : m = m₀ * e + r := (Nat.div_add_mod m m₀).symm
  have hr : r < m₀ := Nat.mod_lt _ hm₀pos
  clear_value e r
  have huF0 : b / π₀ ^ e ≠ 0 := div_ne_zero hb0 (pow_ne_zero _ hπ0)
  have huord : ord τ (b / π₀ ^ e) = r := by
    rw [div_eq_mul_inv, ord_mul τ hb0 (inv_ne_zero (pow_ne_zero _ hπ0)),
      ord_inv τ (pow_ne_zero _ hπ0), ord_pow τ hπ0, hπord, hmo]
    have : (m : ℤ) = (m₀ : ℤ) * e + r := by exact_mod_cast hmer
    rw [this]; ring
  have hr0 : r = 0 := by
    by_contra hne
    have := hmin _ huF0 (by rw [huord]; omega)
    rw [huord] at this
    omega
  have huno : ‖τ (b / π₀ ^ e)‖ = 1 := (norm_eq_one_iff_ord τ huF0).2 (by rw [huord, hr0]; rfl)
  let u : NV τ.toRingHom := ⟨b / π₀ ^ e, huno.le⟩
  have he1 : 1 ≤ e := by
    have hmm : (m₀ : ℤ) ≤ m := by rw [← hmo]; exact hmin b hb0 hbpos
    by_contra h
    have he0 : e = 0 := by omega
    rw [he0] at hmer
    omega
  refine ⟨B, ⟨b, hb1.le⟩, u, e, rfl, (isUnit_NV u).2 huno, he1, Subtype.ext ?_⟩
  change b = b / π₀ ^ e * π₀ ^ e
  field_simp

end

end HT.PL

#print axioms HT.PL.exists_place_padic
