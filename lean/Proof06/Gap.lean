import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform strict gap for the sine test of the manuscript.
The positive degree k is represented as n+1. Each monomial has exactly k
factors after padding with the scale coordinate none. Repetitions and
zero coefficients, including a zero polynomial, are allowed. -/
namespace Proof06
noncomputable section
open Real Finset

private theorem prod_diff {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hu : ∀ j, |u j| ≤ B) (hv : ∀ j, |v j| ≤ B) (hd : ∀ j, |u j - v j| ≤ δ) :
    |(∏ j ∈ s, u j) - ∏ j ∈ s, v j| * B ≤ (s.card : ℝ) * B ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, pow_succ]
    let U := ∏ j ∈ t, u j
    let V := ∏ j ∈ t, v j
    have hm : |V| ≤ B ^ t.card := by
      unfold V
      rw [Finset.abs_prod, ← Finset.prod_const]
      exact prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hv j)
    have e : |u i * U - v i * V| ≤ B * |U-V| + δ * B ^ t.card := by
      rw [show u i * U - v i * V = u i * (U-V) + (u i - v i)*V by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hu i) le_rfl (abs_nonneg _) hB.le)
        (mul_le_mul (hd i) hm (abs_nonneg _) hδ)
    change |U-V| * B ≤ _ at ih
    change |u i * U - v i * V| * B ≤ _
    linarith only [mul_le_mul_of_nonneg_right e hB.le,
      mul_le_mul_of_nonneg_right ih hB.le]

private theorem round_dist (x : ℝ) : |x - π * (round (x / π) : ℝ)| ≤ π / 2 := by
  have he := mul_le_mul_of_nonneg_left (abs_sub_round (x / π)) pi_pos.le
  rw [← abs_of_pos pi_pos, ← abs_mul, abs_of_pos pi_pos] at he
  rw [mul_sub, mul_div_cancel₀ _ pi_pos.ne'] at he
  linarith

private theorem chord (x : ℝ) (j : ℤ) (h : |x - π * (j : ℝ)| ≤ π/2) :
    |x - π * (j : ℝ)| ≤ 2 * |sin x| := by
  have hsign : |(-1:ℝ)^j| = 1 := by
    rcases Int.even_or_odd j with hj | hj
    · rw [hj.neg_one_zpow, abs_one]
    · rw [hj.neg_one_zpow, abs_neg, abs_one]
  rw [mul_comm π (j:ℝ)] at h ⊢
  have hchord := Real.mul_abs_le_abs_sin h
  rw [sin_sub_int_mul_pi, abs_mul, hsign, one_mul] at hchord
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at hchord
  linarith only [hchord, mul_le_mul_of_nonneg_left pi_lt_four.le (abs_nonneg (sin x))]

abbrev Phase (l : ℕ) := Option (Fin l) → ℝ

structure HomogeneousCode (l n N : ℕ) where
  coeff : Fin N → ℤ
  slot : Fin N → Fin (n+1) → Option (Fin l)

namespace HomogeneousCode
variable {l n N : ℕ} (P : HomogeneousCode l n N)

def val (b : Fin l → ℤ) : Option (Fin l) → ℤ
  | none => 1
  | some j => b j

def eval (b : Fin l → ℤ) : ℤ :=
  ∑ i, P.coeff i * ∏ j, val b (P.slot i j)

def hom (t : Phase l) : ℝ :=
  ∑ i, (P.coeff i : ℝ) * ∏ j, t (P.slot i j)

def mass : ℝ := ∑ i, |(P.coeff i : ℝ)|

def grid (b : Fin l → ℤ) : Phase l := fun j => π * (val b j : ℝ)

def size (t : Phase l) : ℝ := √(1 + ∑ i, t i ^ 2)

def weight (t : Phase l) : ℝ :=
  16 * ((n:ℝ)+1) * (1 + P.mass) * (2 * size t)^n

def test (t : Phase l) : ℝ :=
  1 - (t none - 3)^2 - (P.hom t)^2 - (P.weight t)^2 * ∑ j, sin (t j)^2

theorem grid_eval (b : Fin l → ℤ) :
    P.hom (grid b) = π^(n+1) * (P.eval b : ℝ) := by
  simp only [hom,grid,eval,Finset.prod_mul_distrib,Finset.prod_const,card_univ,
    Fintype.card_fin,Int.cast_sum,Int.cast_mul,Int.cast_prod,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem mass_nonneg : 0 ≤ P.mass := sum_nonneg (fun _ _ => abs_nonneg _)

theorem size_ge (t : Phase l) : 1 ≤ size t := by
  have hs : 0 ≤ ∑ i, t i ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  exact (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ 1 + ∑ i, t i ^ 2)).mpr
    (by linarith)

theorem coord_le (t : Phase l) (i) : |t i| ≤ size t := by
  have hs : 0 ≤ ∑ i, t i ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hi : t i ^ 2 ≤ ∑ j, t j ^ 2 :=
    Finset.single_le_sum (f := fun j => t j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  apply (Real.le_sqrt (abs_nonneg _) (by linarith : 0 ≤ 1 + ∑ j, t j ^ 2)).mpr
  rw [sq_abs]
  linarith

theorem weight_ge (t : Phase l) : 16 ≤ P.weight t := by
  have hw : 1 ≤ (2 * size t)^n := one_le_pow₀ (by linarith [size_ge t])
  have hm : 1 ≤ 1 + P.mass := by linarith [P.mass_nonneg]
  have hn : 1 ≤ (n:ℝ)+1 := by simp
  unfold weight
  calc
    (16:ℝ) = 16 * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

theorem hom_diff (t u : Phase l) {B δ : ℝ} (hb : 0 < B) (hd : 0 ≤ δ)
    (ht : ∀ j, |t j| ≤ B) (hu : ∀ j, |u j| ≤ B) (he : ∀ j, |t j - u j| ≤ δ) :
    |P.hom t - P.hom u| ≤ P.mass * (((n:ℝ)+1) * B^n * δ) := by
  unfold hom mass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := prod_diff univ (fun j => t (P.slot i j)) (fun j => u (P.slot i j)) hb hd
    (fun _ => ht _) (fun _ => hu _) (fun _ => he _)
  rw [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, pow_succ] at h
  apply le_of_mul_le_mul_right _ hb
  linarith only [h]

theorem gap_yes {b : Fin l → ℤ} (hb : P.eval b = 0) :
    1/2 < P.test (grid b) := by
  have hs (j) : sin (grid b j) = 0 := by
    unfold grid
    rw [mul_comm, sin_int_mul_pi]
  simp only [test, grid_eval, hb, Int.cast_zero, hs, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, mul_zero, sub_zero]
  simp only [grid, val, Int.cast_one, mul_one]
  nlinarith [pi_gt_three, pi_lt_d2]


/-- The normalization agrees exactly with the manuscript with k = n+1. -/
theorem weight_identity (t : Phase l) :
    P.weight t ^ 2 = (8 * ((n:ℝ)+1) * (1 + P.mass) * 2^(n+1))^2 *
      (1 + ∑ j, t j ^ 2)^n := by
  have hs : (size t)^2 = 1 + ∑ j, t j ^ 2 :=
    Real.sq_sqrt (by positivity)
  unfold weight
  rw [← hs, mul_pow (2:ℝ) (size t) n, pow_succ]
  ring

/-- A gap violation yields an actual integer solution, even for large real phases. -/
theorem extract {t : Phase l} (h : -(1/2:ℝ) < P.test t) :
    ∃ b, P.eval b = 0 := by
  let W := P.weight t
  have h16 : 16 ≤ W := P.weight_ge t
  have hw : 0 < W := by linarith
  have ht : 1 ≤ size t := size_ge t
  have ht' : 0 < 2 * size t := by linarith
  have hs : 0 ≤ ∑ j, sin (t j)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  change -(1/2:ℝ) < 1 - (t none - 3)^2 - (P.hom t)^2 - W^2 * ∑ j, sin (t j)^2 at h
  have hpen := mul_nonneg (sq_nonneg W) hs
  have hc : |t none - 3| ≤ 5/4 :=
    abs_le_of_sq_le_sq (by linarith only [h, hpen, sq_nonneg (P.hom t)]) (by norm_num)
  have hq : |P.hom t| ≤ 5/4 :=
    abs_le_of_sq_le_sq (by linarith only [h, hpen, sq_nonneg (t none - 3)]) (by norm_num)
  have hsin (j) : W * |sin (t j)| ≤ 2 := by
    have hj := Finset.single_le_sum (f := fun j => sin (t j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq_abs]
    linarith only [h, sq_nonneg (P.hom t), sq_nonneg (t none - 3),
      mul_le_mul_of_nonneg_left hj (sq_nonneg W)]
  let b := fun j : Fin l => round (t (some j) / π)
  have hround (j) : |t j - grid b j| ≤ π / 2 := by
    cases j with
    | none =>
      simp only [grid, val, Int.cast_one, mul_one]
      rw [abs_le] at hc ⊢
      constructor <;> linarith [pi_gt_three,pi_lt_d2]
    | some j => exact round_dist _
  have hd (j) : |t j - grid b j| ≤ 4 / W := by
    apply (chord (t j) (val b j) (hround j)).trans
    rw [le_div_iff₀ hw]
    linarith only [hsin j]
  have small : 4 / W ≤ 1 := by rw [div_le_iff₀ hw]; linarith
  have bx (j) : |t j| ≤ 2 * size t := by linarith [coord_le t j]
  have by' (j) : |grid b j| ≤ 2 * size t := by
    have e := abs_sub_le (grid b j) (t j) 0
    rw [sub_zero, sub_zero, abs_sub_comm (grid b j) (t j)] at e
    linarith only [hd j, e, small, ht, coord_le t j]
  have dq : |P.hom t - P.hom (grid b)| ≤ 1/4 := by
    apply (P.hom_diff t (grid b) ht' (by positivity : 0 ≤ 4 / W) bx by' hd).trans
    have he : P.mass * (((n:ℝ)+1) * (2 * size t)^n * (4 / W)) =
        (4 * ((n:ℝ)+1) * P.mass * (2 * size t)^n) / W := by ring
    rw [he, div_le_iff₀ hw]
    change _ ≤ 1/4 * (16 * ((n:ℝ)+1) * (1 + P.mass) * (2 * size t)^n)
    linarith only [show 0 ≤ ((n:ℝ)+1) * (2 * size t)^n by positivity]
  have bound : |P.hom (grid b)| ≤ 3/2 := by
    have e := abs_sub_le (P.hom (grid b)) (P.hom t) 0
    rw [sub_zero, sub_zero, abs_sub_comm (P.hom (grid b)) (P.hom t)] at e
    linarith only [e, dq, hq]
  refine ⟨b, ?_⟩
  by_contra hne
  have hi : (1:ℝ) ≤ |(P.eval b : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hp : π ≤ π^(n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith [pi_gt_three] : 1 ≤ π)
      (by omega : 1 ≤ n+1)
  rw [grid_eval, abs_mul, abs_of_pos (pow_pos pi_pos _)] at bound
  linarith only [hp, bound, pi_gt_three, mul_le_mul_of_nonneg_left hi (pow_pos pi_pos (n+1)).le]

theorem gap_no (h : ¬∃ b, P.eval b = 0) (t : Phase l) :
    P.test t ≤ -(1/2:ℝ) :=
  le_of_not_gt (fun ha => h (P.extract ha))

theorem positive_iff : (∃ t, 0 < P.test t) ↔ (∃ b, P.eval b = 0) := by
  constructor
  · rintro ⟨t,ht⟩
    exact P.extract (t := t) (by linarith)
  · rintro ⟨b,hb⟩
    exact ⟨grid b, lt_trans (by norm_num) (P.gap_yes hb)⟩

end HomogeneousCode
end
end Proof06

