import HTLocal

/-!
# SF2: rules for `q`-adic sums, telescoping, the max-kernel lemma, uniqueness
-/

namespace HT

open PowerSeries

noncomputable section

section Sums
variable {A : Type*} [CommRing A] {t u : ℕ → PowerSeries A}

lemma qsum_congr (h : ∀ k, t k = u k) : qsum t = qsum u := congrArg qsum (funext h)

lemma qsum_zero' : qsum (fun _ => (0 : PowerSeries A)) = 0 := by ext n; simp [qsum]

lemma qsum_add (ht : ∀ k, X ^ k ∣ t k) (hu : ∀ k, X ^ k ∣ u k) :
    qsum (fun k => t k + u k) = qsum t + qsum u := by
  ext n
  rw [map_add, coeff_qsum ht (Nat.lt_succ_self n), coeff_qsum hu (Nat.lt_succ_self n),
    coeff_qsum (fun k => (ht k).add (hu k)) (Nat.lt_succ_self n), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => map_add _ _ _

lemma qsum_mul_left (ht : ∀ k, X ^ k ∣ t k) (c : PowerSeries A) :
    c * qsum t = qsum fun k => c * t k := by
  refine qsum_unique (fun k => (ht k).mul_left c) fun L => ?_
  rw [← Finset.mul_sum, ← mul_sub]
  exact (qsum_sub_dvd ht L).mul_left c

lemma qsum_mul_right (ht : ∀ k, X ^ k ∣ t k) (c : PowerSeries A) :
    qsum t * c = qsum fun k => t k * c := by
  rw [mul_comm, qsum_mul_left ht]; exact qsum_congr fun k => mul_comm _ _

lemma qsum_neg (ht : ∀ k, X ^ k ∣ t k) : qsum (fun k => -t k) = -qsum t := by
  rw [← neg_one_mul, qsum_mul_left ht]; exact qsum_congr fun k => by ring

lemma qsum_sub (ht : ∀ k, X ^ k ∣ t k) (hu : ∀ k, X ^ k ∣ u k) :
    qsum (fun k => t k - u k) = qsum t - qsum u := by
  rw [sub_eq_add_neg, ← qsum_neg hu, ← qsum_add ht fun k => (dvd_neg).2 (hu k)]
  exact qsum_congr fun k => sub_eq_add_neg _ _

lemma qsum_succ (ht : ∀ k, X ^ k ∣ t k) : qsum t = t 0 + qsum fun k => t (k + 1) := by
  symm
  refine qsum_unique ht fun L => ?_
  have ht' : ∀ k, X ^ k ∣ t (k + 1) := fun k => (pow_dvd_pow _ (Nat.le_succ k)).trans (ht _)
  rcases L with _ | L
  · simp
  · rw [Finset.sum_range_succ']
    have h1 : X ^ (L + 1) ∣ qsum (fun k => t (k + 1)) - ∑ k ∈ Finset.range (L + 1), t (k + 1) :=
      qsum_sub_dvd ht' (L + 1)
    rw [Finset.sum_range_succ] at h1
    have h2 := h1.add (ht (L + 1))
    convert h2 using 1; ring

lemma qsum_dvd {n : ℕ} (h : ∀ k, X ^ n ∣ t k) : X ^ n ∣ qsum t := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [qsum, coeff_mk, map_sum]
  exact Finset.sum_eq_zero fun k _ => coeff_eq_zero_of_X_dvd (h k) hm

lemma qsum_comm {t : ℕ → ℕ → PowerSeries A} (h1 : ∀ s u, X ^ s ∣ t s u) (h2 : ∀ s u, X ^ u ∣ t s u) :
    qsum (fun s => qsum fun u => t s u) = qsum fun u => qsum fun s => t s u := by
  ext n
  rw [coeff_qsum (fun s => qsum_dvd fun u => h1 s u) (Nat.lt_succ_self n),
    coeff_qsum (fun u => qsum_dvd fun s => h2 s u) (Nat.lt_succ_self n)]
  rw [Finset.sum_congr rfl fun s _ => coeff_qsum (h2 s) (Nat.lt_succ_self n),
    Finset.sum_congr rfl fun u _ => coeff_qsum (fun s => h1 s u) (Nat.lt_succ_self n)]
  exact Finset.sum_comm

lemma qsum_finite {L : ℕ} (h : ∀ k, L ≤ k → t k = 0) (ht : ∀ k, X ^ k ∣ t k) :
    qsum t = ∑ k ∈ Finset.range L, t k := by
  symm
  refine qsum_unique ht fun M => ?_
  rcases le_total M L with h1 | h1
  · rw [← Finset.sum_range_add_sum_Ico _ h1, add_sub_cancel_left]
    exact Finset.dvd_sum fun k hk => (pow_dvd_pow _ (Finset.mem_Ico.1 hk).1).trans (ht k)
  · rw [← Finset.sum_range_add_sum_Ico _ h1, Finset.sum_eq_zero (s := Finset.Ico L M)
      fun k hk => h k (Finset.mem_Ico.1 hk).1]
    simp

/-- Regrouping of a sum over chain kinds. -/
lemma qsum_regroup (ht : ∀ k, X ^ k ∣ t k) :
    qsum t = t 0 + t 1 + qsum fun b => if b = 0 then 0 else t (2 * b) + t (2 * b + 1) := by
  have hu : ∀ b, X ^ b ∣ (if b = 0 then 0 else t (2 * b) + t (2 * b + 1)) := by
    intro b
    split_ifs
    · exact dvd_zero _
    · exact ((pow_dvd_pow _ (by omega)).trans (ht _)).add ((pow_dvd_pow _ (by omega)).trans (ht _))
  have hv : ∀ b, X ^ b ∣ t (2 * b) + t (2 * b + 1) := fun b =>
    ((pow_dvd_pow _ (by omega)).trans (ht _)).add ((pow_dvd_pow _ (by omega)).trans (ht _))
  have h1 : qsum t = qsum fun b => t (2 * b) + t (2 * b + 1) := by
    refine qsum_unique hv fun L => ?_
    have : ∑ k ∈ Finset.range L, (t (2 * k) + t (2 * k + 1)) = ∑ k ∈ Finset.range (2 * L), t k := by
      induction L with
      | zero => simp
      | succ L ih => rw [Finset.sum_range_succ, ih, show 2 * (L + 1) = 2 * L + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [this]
    exact (pow_dvd_pow _ (by omega)).trans (qsum_sub_dvd ht (2 * L))
  rw [h1, qsum_succ hv, qsum_succ hu]
  simp

lemma eq_zero_of_dvd {f : PowerSeries A} (h : ∀ n, X ^ n ∣ f) : f = 0 := by
  ext n
  rw [coeff_eq_zero_of_X_dvd (h (n + 1)) (Nat.lt_succ_self n), map_zero]

/-- Telescoping. -/
lemma qsum_telescope {V : ℕ → PowerSeries A} (hV : ∀ s, X ^ s ∣ V s) (h : ∀ s, t s = V s - V (s + 1)) :
    qsum t = V 0 := by
  symm
  refine qsum_unique (fun k => ?_) fun L => ?_
  · rw [h]; exact (hV k).sub ((pow_dvd_pow _ (Nat.le_succ k)).trans (hV _))
  · rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_range_sub', sub_sub_cancel]
    exact hV L

/-- Uniqueness of a contracting system. -/
lemma eq_zero_of_contract {w : ℕ → PowerSeries A}
    (h : ∀ n, (∀ s, X ^ n ∣ w s) → ∀ s, X ^ (n + 1) ∣ w s) (s : ℕ) : w s = 0 := by
  have : ∀ n s, X ^ n ∣ w s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih => exact h n ih
  exact eq_zero_of_dvd fun n => this n s

end Sums

section Kernel
variable {A : Type*} [CommRing A]

/-- `q = x²`. -/
abbrev Q (A : Type*) [CommRing A] : PowerSeries A := X ^ 2

lemma Q_pow (k : ℕ) : Q A ^ k = X ^ (2 * k) := (pow_mul _ _ _).symm

lemma ker_dvd (s : ℕ) (v : ℕ → PowerSeries A) (u : ℕ) : X ^ u ∣ Q A ^ max s u * v u := by
  rw [Q_pow]; exact (pow_dvd_pow _ (by omega)).mul_right _

/-- **Max-kernel lemma.** -/
lemma max_kernel {v L Qs : ℕ → PowerSeries A} (h0 : L 0 = v 0) (hL : ∀ s, L (s + 1) = L s + v (s + 1))
    (hQ : ∀ s, Qs s - Qs (s + 1) = (1 - Q A) * Q A ^ s * L s) (hd : ∀ s, Q A ^ s ∣ Qs s) (s : ℕ) :
    qsum (fun u => Q A ^ max s u * v u) = Qs s := by
  have hLs : ∀ s, L s = ∑ u ∈ Finset.range (s + 1), v u := by
    intro s
    induction s with
    | zero => simp [h0]
    | succ s ih => rw [hL, ih, Finset.sum_range_succ _ (s + 1)]
  set N : ℕ → PowerSeries A := fun s => qsum (fun u => Q A ^ max s u * v u) with hN
  have hdiff : ∀ s, N s - N (s + 1) = (1 - Q A) * Q A ^ s * L s := by
    intro s
    rw [hN]; beta_reduce
    rw [← qsum_sub (ker_dvd s v) (ker_dvd (s + 1) v), qsum_finite (L := s + 1), hLs, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have := Finset.mem_range.1 hu
      rw [max_eq_left (by omega), max_eq_left (by omega)]; ring
    · intro u hu
      rw [max_eq_right (by omega), max_eq_right (by omega), sub_self]
    · exact fun u => (ker_dvd s v u).sub (ker_dvd (s + 1) v u)
  have hconst : ∀ k s, N s - Qs s = N (s + k) - Qs (s + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro s
      rw [ih s, ← add_assoc]
      linear_combination hdiff (s + k) - hQ (s + k)
  have hz : N s - Qs s = 0 := by
    refine eq_zero_of_dvd fun n => ?_
    rw [hconst n s]
    refine dvd_sub (qsum_dvd fun u => ?_) ?_
    · rw [Q_pow]; exact (pow_dvd_pow _ (by omega)).mul_right _
    · refine Dvd.dvd.trans ?_ (hd (s + n))
      rw [Q_pow]; exact pow_dvd_pow _ (by omega)
  exact sub_eq_zero.1 hz

/-- Uniqueness for the travel system. -/
lemma travel_unique {f v w : ℕ → PowerSeries A}
    (hv : ∀ s, v s = 2 * Q A ^ (s + 1) * (f s + qsum fun u => Q A ^ max s u * v u))
    (hw : ∀ s, w s = 2 * Q A ^ (s + 1) * (f s + qsum fun u => Q A ^ max s u * w u)) (s : ℕ) :
    v s = w s := by
  rw [← sub_eq_zero]
  refine eq_zero_of_contract (w := fun s => v s - w s) (fun n h s => ?_) s
  beta_reduce at h ⊢
  have : v s - w s = 2 * Q A ^ (s + 1) * qsum fun u => Q A ^ max s u * (v u - w u) := by
    rw [hv s, hw s, qsum_congr fun u => mul_sub _ _ _, qsum_sub (ker_dvd s v) (ker_dvd s w)]; ring
  rw [this, Q_pow, pow_succ']
  exact mul_dvd_mul ((dvd_pow_self _ (by omega)).mul_left _) (qsum_dvd fun u => (h u).mul_left _)

end Kernel

/-- The sequences of the proof, `q = x²`, `t = q^s`. -/
structure Ladder (A : Type*) [CommRing A] where
  p : ℕ → PowerSeries A
  h : ℕ → PowerSeries A
  a : ℕ → PowerSeries A
  r : ℕ → PowerSeries A
  b : ℕ → PowerSeries A
  C : PowerSeries A
  hh : ∀ s, p (s + 1) = Q A * h s
  hp : ∀ s, p s = p (s + 1) + (1 - Q A) * Q A ^ s * a s
  ha : ∀ s, a (s + 1) = a s + 2 * Q A ^ (s + 1) * p (s + 1)
  hr : ∀ s, r s = r (s + 1) + (1 - Q A) * Q A ^ (s + 1) * b s
  hb : ∀ s, b (s + 1) = b s + 2 * Q A ^ (s + 1) * r (s + 1)
  hC : 2 * r 0 = b 0 - C
  dp : ∀ s, Q A ^ s ∣ p s
  dh : ∀ s, Q A ^ s ∣ h s
  dr : ∀ s, Q A ^ s ∣ r s
  ca : constantCoeff (a 0) = 1
  cC : constantCoeff C = 1

end

end HT
#print axioms HT.max_kernel
#print axioms HT.travel_unique
#print axioms HT.qsum_regroup
#print axioms HT.qsum_comm
