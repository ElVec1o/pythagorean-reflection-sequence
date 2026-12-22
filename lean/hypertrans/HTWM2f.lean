import HTWM2b
import HTWM2c
import HTWM2l1
import HTWM2l2
import HTWM2l3
import HTWM2l4
import HTWM2l5
import HTWM2l6
import HTWM2l7
import HTWM2l8

/-! HTWM2f: L13, the minimum for k = 0 -/
namespace M3

theorem zero_lb (d e R Lf : Int) (wr wl : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 0)
    (hr : (R ≠ 0 ∧ wr = R.natAbs) ∨ (R = 0 ∧ (wr = 0 ∨ wr = 2)))
    (hl : (Lf ≠ 0 ∧ wl = Lf.natAbs) ∨ (Lf = 0 ∧ (wl = 0 ∨ wl = 2)))
    (hne : ¬ (wr = 0 ∧ wl = 0)) (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) :
    kZero d e R wr Lf wl ∈ lowerBounds (cost0 d e R Lf wr wl) := by
  rintro n ⟨d1, dm, i1, im, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
  have p1 : i1 = 1 ∨ i1 = -1 := h6.1
  have p2 : im = 1 ∨ im = -1 := h7.1
  unfold pm at h1 h2
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl
  · exact zero_lb_pppp R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_pppm R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_ppmp R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_ppmm R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_pmpp R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_pmpm R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_pmmp R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_pmmm R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_mppp R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_mppm R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_mpmp R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_mpmm R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_mmpp R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_mmpm R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_mmmp R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8
  · exact zero_lb_mmmm R Lf wr wl hR hL hr hl hne i1 im p1 p2 h3 h4 h5 h6 h7 h8

theorem least_zero (d e R Lf : Int) (wr wl : Nat) (hR : R % 2 = 0) (hL : Lf % 2 = 0)
    (hr : Wt R wr) (hl : Wt Lf wl) (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1)
    (hne : ¬ (wr = 0 ∧ wl = 0)) :
    IsLeast (cost0 d e R Lf wr wl) (kZero d e R wr Lf wl) := by
  unfold Wt at hr hl
  refine ⟨?_, zero_lb d e R Lf wr wl hR hL hr hl hne hd he⟩
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl
  · exact zero_mem_p_p R Lf wr wl hR hL hr hl hne
  · exact zero_mem_p_m R Lf wr wl hR hL hr hl hne
  · exact zero_mem_m_p R Lf wr wl hR hL hr hl hne
  · exact zero_mem_m_m R Lf wr wl hR hL hr hl hne

end M3
