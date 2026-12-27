import Base
namespace HB
theorem cSupport (x : ℝ) (hx : 0 < x) : 1 + x^2 < (1+x^2/2)^2 := by
  have h1 : 0 < x ^ 4 := by positivity
  have h2 : (1 + x ^ 2 / 2) ^ 2 = 1 + x ^ 2 + x ^ 4 / 4 := by ring
  linarith
theorem rSupport (a t d x : ℝ) (ha : 1 ≤ a) (ht : 2 ≤ t) (hd : 0 < d) (hx : 0 < x) (h : x < d) : a^2 + x^2 < (a+d*x*t)^2 := by
  have h1 : 1 ≤ 2 * a * t := by nlinarith
  have h2 : 0 ≤ d * x := by positivity
  have h3 : d * x ≤ 2 * a * d * x * t := by
    calc d * x = 1 * (d * x) := by ring
      _ ≤ (2 * a * t) * (d * x) := mul_le_mul_of_nonneg_right h1 h2
      _ = 2 * a * d * x * t := by ring
  calc a ^ 2 + x ^ 2
      < a ^ 2 + d * x := by nlinarith
    _ ≤ a ^ 2 + 2 * a * d * x * t + (d * x * t) ^ 2 := by linarith [sq_nonneg (d * x * t)]
    _ = (a + d * x * t) ^ 2 := by ring
theorem linExt (a b c x y : ℝ) (h : a < b) (k : b < c) (u : x+a*y < 0) (v : 0 < x+b*y) : 0 < x+c*y := by
  have hy : 0 < y := by nlinarith
  nlinarith
theorem linMid (a b c x y : ℝ) (h : a < b) (k : b < c) (u : 0 < x+a*y) (v : 0 < x+c*y) : 0 < x+b*y := by nlinarith [mul_pos (sub_pos.mpr k) u, mul_pos (sub_pos.mpr h) v]
