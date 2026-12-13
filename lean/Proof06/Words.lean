import Proof06.Interior
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Positive-time finite words for a quadratic field plus arbitrary constant
inputs in a subspace. Each individual arc has ambient derivatives at its
two ends. No compatibility of those derivatives across switches is imposed. -/
namespace Proof06
noncomputable section
open Set Filter Topology Relation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Piece (F : E →L[ℝ] E →L[ℝ] E) (B : Submodule ℝ E) (x y : E) : Prop :=
  ∃ b ∈ B, ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → E, γ 0 = x ∧ γ T = y ∧
    ∀ t ∈ Icc 0 T, HasDerivAt γ (F (γ t) (γ t) + b) t

abbrev Reach (F : E →L[ℝ] E →L[ℝ] E) (B : Submodule ℝ E) :=
  TransGen (Piece F B)

variable {F : E →L[ℝ] E →L[ℝ] E} {B : Submodule ℝ E} {x y : E}

theorem Piece.reflect (h : Piece F B x y) : Piece F B (-y) (-x) := by
  obtain ⟨b,hb,T,ht,γ,ha,hz,d⟩ := h
  refine ⟨b,hb,T,ht,fun t => -γ (T-t),by simp [hz],by simp [ha],?_⟩
  intro t h
  have a : T - t ∈ Icc 0 T := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have ds : HasDerivAt (fun s => T-s) (-1) t := (hasDerivAt_id' t).const_sub T
  simpa [Function.comp_def,add_comm] using ((d _ a).scomp t ds).neg

theorem Piece.scale (h : Piece F B x y) {c₀ : ℝ} (hl : 0 < c₀) :
    Piece F B (c₀ • x) (c₀ • y) := by
  obtain ⟨b,hb,T,ht,γ,ha,hz,d⟩ := h
  refine ⟨c₀ • c₀ • b,B.smul_mem _ (B.smul_mem _ hb),
    T / c₀,div_pos ht hl,fun t => c₀ • γ (c₀*t),by simp [ha],?_,?_⟩
  · simp only [mul_div_cancel₀ _ hl.ne',hz]
  intro t h
  have a : c₀*t ∈ Icc 0 T := ⟨mul_nonneg hl.le h.1,
    by rw [mul_comm]; exact (le_div_iff₀ hl).mp h.2⟩
  have ds : HasDerivAt (fun s => c₀*s) c₀ t := by simpa using (hasDerivAt_id' t).const_mul c₀
  simpa [Function.comp_def,smul_add] using ((d _ a).scomp t ds).const_smul c₀

theorem reflect_reach (h : Reach F B x y) : Reach F B (-y) (-x) := by
  induction h with
  | single a => exact .single a.reflect
  | tail _ a ih => exact TransGen.head a.reflect ih

theorem scale_reach (h : Reach F B x y) {c : ℝ} (hc : 0 < c) :
    Reach F B (c • x) (c • y) := by
  induction h with
  | single a => exact .single (a.scale hc)
  | tail _ a ih => exact .tail ih (a.scale hc)

variable [FiniteDimensional ℝ E]

private theorem projection (S : Submodule ℝ E) :
    ∃ P : E →L[ℝ] E, (∀ z, P z ∈ S) ∧ ∀ z ∈ S, P z = z := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective S.subtype
    (LinearMap.ker_eq_bot.mpr S.injective_subtype)
  refine ⟨LinearMap.toContinuousLinearMap (S.subtype.comp g),fun z => (g z).property,?_⟩
  intro z hz
  exact congrArg (fun a : S => a.val) (DFunLike.congr_fun hg ⟨z,hz⟩)

/-- Invariance on one existing arc, even for an incomplete vector field.
Apply Grönwall to Qγ, with Q = 1 - P and P a projection onto S. -/
theorem Piece.invariant (h : Piece F B x y) {S : Submodule ℝ E}
    (hi : B ≤ S) (hf : ∀ z ∈ S, F z z ∈ S) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨b,hb,T,ht,γ,ha,hz,d⟩ := h
  obtain ⟨P,imP,hP⟩ := projection S
  let Q : E →L[ℝ] E := 1 - P
  have hQ (z : E) : Q z = z - P z := rfl
  have kill (z : E) (h : z ∈ S) : Q z = 0 := by rw [hQ,hP z h,sub_self]
  have c : ContinuousOn γ (Icc 0 T) := fun t h => (d _ h).continuousAt.continuousWithinAt
  obtain ⟨M,bM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  obtain ⟨N,bN⟩ := isCompact_Icc.exists_bound_of_continuousOn (P.continuous.comp_continuousOn c)
  let K := ‖Q‖ * ‖F‖ * (M+N)
  have hbound (t : ℝ) (h : t ∈ Icc 0 T) :
      ‖Q (F (γ t) (γ t) + b)‖ ≤ K * ‖Q (γ t)‖ := by
    let z := γ t
    have he : Q (F z z + b) = Q (F (Q z) z + F (P z) (Q z)) := by
      rw [hQ z,map_sub,ContinuousLinearMap.sub_apply (F z) (F (P z)) z,map_sub,
        sub_add_sub_cancel,map_sub,map_add,kill b (hi hb),kill _ (hf _ (imP z))]
      simp
    have bn : ‖P z‖ ≤ N := bN t h
    rw [he]
    calc
      _ ≤ ‖Q‖ * (‖F (Q z) z‖ + ‖F (P z) (Q z)‖) :=
        (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
      _ ≤ ‖Q‖ * (‖F‖ * ‖Q z‖ * ‖z‖ + ‖F‖ * ‖P z‖ * ‖Q z‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (F.le_opNorm₂ _ _) (F.le_opNorm₂ _ _)) (norm_nonneg _)
      _ = ‖Q‖ * ‖F‖ * (‖z‖ + ‖P z‖) * ‖Q z‖ := by ring
      _ ≤ K * ‖Q (γ t)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add (bM t h) bn)
            (mul_nonneg (norm_nonneg Q) (norm_nonneg F))) (norm_nonneg _)
  have dz : Q (γ T) = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := fun t => Q (F (γ t) (γ t) + b)) (K := K) (Q.continuous.comp_continuousOn c)
      ?_ ?_ (fun t h => hbound t (Ico_subset_Icc_self h)) _ ⟨ht.le,le_rfl⟩
    · exact fun t h => Q.hasFDerivAt.comp_hasDerivWithinAt t
        (d t (Ico_subset_Icc_self h)).hasDerivWithinAt
    · exact kill _ (ha.symm ▸ hx)
  rw [hz,hQ] at dz
  exact (sub_eq_zero.mp dz).symm ▸ imP y

theorem invariant_reach (h : Reach F B x y) {S : Submodule ℝ E}
    (hi : B ≤ S) (hf : ∀ z ∈ S, F z z ∈ S) (hx : x ∈ S) : y ∈ S := by
  induction h with
  | single a => exact a.invariant hi hf hx
  | tail _ a ih => exact a.invariant hi hf ih

end
end Proof06
