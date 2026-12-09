/-
DevGauss.lean  --  Mathlib-free (Lean core v4.13.0).  Imports DevUncond.

Gauss's lemma for μ = ct² − et + c with gcd(c, e) = 1 (given as a Bézout identity uc + ve = 1):
  if P ∈ Λ is a multiple of μ in Q[t, t⁻¹] (i.e. d·P = μ·m with 0 ≠ d ∈ Z, m ∈ Λ),
  then P is a multiple of μ in Λ.
(`gauss_quad`.)  The core is `dvd_all`: if d divides every coefficient of μ·m then d divides
every coefficient of m.  Proof (McCoy-type, by induction on the width of the set of
coefficients of m not divisible by d): at the top such index q, the coefficient q+2 of μm gives
d | c·m_q; induction applied to c·m gives d | c·m; the coefficient q+1 then gives d | e·m_q;
induction applied to e·m gives d | e·m; hence d | (uc + ve)·m = m.

Consequence (`MqQ_eq_Mq`, `thm_quad_uncond_Q`): in thm:quad the model may be taken to be
L ⋉ (image of Λ in Q[t, t⁻¹]/(μ)), with the kernel computed through Q[t, t⁻¹].  The only input
left unformalised is then: Q[t, t⁻¹]/(μ) → C, t ↦ ζ_T, is injective (μ is, up to a scalar, the
minimal polynomial of ζ_T over Q: ζ_T is a root and μ has no rational root, its discriminant
e² − 4c² being negative), and ζ_T is not a root of unity.
-/
import DevUncond

namespace Dev

theorem dvd_of_eq {d X Y : Int} (h : X = Y) (hd : d ∣ Y) : d ∣ X := h ▸ hd

theorem dvd_mul_of {d x : Int} (h : d ∣ x) (k : Int) : d ∣ k * x :=
  Int.dvd_trans h (Int.dvd_mul_left k x)

theorem dvd3 {d A B C : Int} (hA : d ∣ A) (hB : d ∣ B) (hC : d ∣ C) : d ∣ A - B + C :=
  Int.dvd_add (Int.dvd_sub hA hB) hC

theorem muMul_smul (c e k : Int) (m : Int → Int) (j : Int) :
    muMul c e (fun i => k * m i) j = k * muMul c e m j := by
  show c * (k * m j) - e * (k * m (j - 1)) + c * (k * m (j - 2)) =
    k * (c * m j - e * m (j - 1) + c * m (j - 2))
  rw [Int.mul_left_comm c k (m j), Int.mul_left_comm e k, Int.mul_left_comm c k (m (j - 2)),
    Int.mul_add, Int.mul_sub]

theorem dvd_window {c e d u v : Int} (huv : u * c + v * e = 1) :
    ∀ (S : Nat) (m : Int → Int) (a : Int), (∀ j, ¬ d ∣ m j → a ≤ j ∧ j < a + S) →
      (∀ j, d ∣ muMul c e m j) → ∀ j, d ∣ m j
  | 0, m, a, hw, _, j => Classical.byContradiction fun h => by have := hw j h; omega
  | S + 1, m, a, hw, hmu, j => by
    have IH := dvd_window (d := d) huv S
    by_cases hq : d ∣ m (a + S)
    · refine IH m a (fun i hi => ?_) hmu j
      have := hw i hi
      have : i ≠ a + S := fun h => hi (by subst h; exact hq)
      constructor <;> omega
    · have out : ∀ i, a + S < i → d ∣ m i := fun i hi =>
        Classical.byContradiction fun h => by have := hw i h; omega
      -- d | c·m_q from the coefficient q + 2
      have h2 := hmu (a + S + 2)
      unfold muMul at h2
      have hcq : d ∣ c * m (a + S) := by
        refine dvd_of_eq ?_ (Int.dvd_add (Int.dvd_sub h2 (dvd_mul_of (out (a + S + 2) (by omega)) c))
          (dvd_mul_of (out (a + S + 1) (by omega)) e))
        rw [fun_arg (A := m) (show a + S + 2 - 2 = a + S by omega),
          fun_arg (A := m) (show a + S + 2 - 1 = a + S + 1 by omega)]
        omega
      -- induction on c·m
      have hc : ∀ i, d ∣ c * m i := by
        refine IH (fun i => c * m i) a (fun i hi => ?_) (fun i => ?_)
        · have hmi : ¬ d ∣ m i := fun h => hi (dvd_mul_of h c)
          have := hw i hmi
          have : i ≠ a + S := fun h => hi (by subst h; exact hcq)
          constructor <;> omega
        · rw [muMul_smul]; exact dvd_mul_of (hmu i) c
      -- d | e·m_q from the coefficient q + 1
      have h1 := hmu (a + S + 1)
      unfold muMul at h1
      have heq : d ∣ e * m (a + S) := by
        refine dvd_of_eq ?_ (Int.dvd_sub (Int.dvd_add (hc (a + S + 1)) (hc (a + S - 1))) h1)
        rw [fun_arg (A := m) (show a + S + 1 - 1 = a + S by omega),
          fun_arg (A := m) (show a + S + 1 - 2 = a + S - 1 by omega)]
        omega
      have he : ∀ i, d ∣ e * m i := by
        refine IH (fun i => e * m i) a (fun i hi => ?_) (fun i => ?_)
        · have hmi : ¬ d ∣ m i := fun h => hi (dvd_mul_of h e)
          have := hw i hmi
          have : i ≠ a + S := fun h => hi (by subst h; exact heq)
          constructor <;> omega
        · rw [muMul_smul]; exact dvd_mul_of (hmu i) e
      refine dvd_of_eq ?_ (Int.dvd_add (dvd_mul_of (hc j) u) (dvd_mul_of (he j) v))
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, huv, Int.one_mul]

/-- if d divides every coefficient of μ·m then d divides every coefficient of m -/
theorem dvd_all {c e d u v : Int} (huv : u * c + v * e = 1) {m : Int → Int} (hm : FinSupp m)
    (hmu : ∀ j, d ∣ muMul c e m j) : ∀ j, d ∣ m j := by
  obtain ⟨N, hN⟩ := hm
  refine dvd_window huv (2 * N + 1) m (-(N : Int)) (fun j hj => ?_) hmu
  have hne : m j ≠ 0 := fun h => hj (by rw [h]; exact Int.dvd_zero d)
  have := hN j hne
  constructor <;> omega

/-- multiples of μ in Q[t, t⁻¹] that lie in Λ -/
def MqQ (c e : Int) (b : Int → Int) : Prop :=
  ∃ d : Int, d ≠ 0 ∧ ∃ m, FinSupp m ∧ ∀ j, d * b j = muMul c e m j

/-- **Gauss's lemma** for μ = ct² − et + c, gcd(c, e) = 1 -/
theorem gauss_quad {c e u v : Int} (huv : u * c + v * e = 1) (b : Int → Int) :
    MqQ c e b ↔ Mq c e b := by
  constructor
  · rintro ⟨d, hd, m, hm, hbm⟩
    have hdv := dvd_all huv hm (fun j => ⟨b j, (hbm j).symm⟩)
    obtain ⟨m2, hm2⟩ : ∃ m2 : Int → Int, ∀ i, m i = d * m2 i :=
      ⟨fun i => m i / d, fun i => (Int.mul_ediv_cancel' (hdv i)).symm⟩
    refine ⟨m2, ?_, fun j => ?_⟩
    · obtain ⟨N, hN⟩ := hm
      refine ⟨N, fun k hk => hN k ?_⟩
      rw [hm2 k]; intro h0
      rcases Int.mul_eq_zero.1 h0 with h | h
      · exact hd h
      · exact hk h
    · apply Int.eq_of_mul_eq_mul_left hd
      rw [hbm j, ← muMul_smul]
      rw [show m = (fun i => d * m2 i) from funext hm2]
  · rintro ⟨m, hm, hbm⟩
    exact ⟨1, by decide, m, hm, fun j => by rw [Int.one_mul]; exact hbm j⟩

theorem MqQ_eq_Mq {c e u v : Int} (huv : u * c + v * e = 1) : MqQ c e = Mq c e :=
  funext fun b => propext (gauss_quad huv b)

/-- **thm:quad with the kernel computed in Q[t, t⁻¹]/(μ)**: gcd(c, e) = 1 given by Bézout -/
theorem thm_quad_uncond_Q {c e u v : Int} (hc : 2 ≤ c) (he : 0 < e) (he2 : e < 2 * c)
    (hne : e ≠ c) (huv : u * c + v * e = 1) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1) :
    IdealM (MqQ c (sgn * e)) ∧
    ∀ hM : IdealM (MqQ c (sgn * e)),
      KerHyp (evM hM) (MqQ c (sgn * e)) ∧
      (∀ d : Nat, 2 * (d : Int) < lam c e → sph eval d = sph (fun w => evM hM (eval w)) d) ∧
      (∃ n : Nat, 2 * (n : Int) = lam c e ∧ sph (fun w => evM hM (eval w)) n < sph eval n) := by
  have huv' : u * c + (sgn * v) * (sgn * e) = 1 := by
    rcases hsgn with h | h <;> subst h
    · rw [Int.one_mul, Int.one_mul]; exact huv
    · simp only [Int.neg_mul, Int.one_mul, Int.mul_neg, Int.neg_neg]; exact huv
  have hpar : c % 2 = 1 ∨ e % 2 = 1 := by
    refine Classical.byContradiction fun h => ?_
    have hc2 : c % 2 = 0 := by omega
    have he2' : e % 2 = 0 := by omega
    have := mul_even_r (x := u) hc2
    have := mul_even_r (x := v) he2'
    omega
  rw [MqQ_eq_Mq huv']
  exact thm_quad_uncond hc he he2 hne hpar sgn hsgn

end Dev
