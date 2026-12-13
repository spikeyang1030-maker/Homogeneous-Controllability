import Proof06.Words

/-! Exact controllability from a common open subset of the closures.
The two local ODE facts used below are explicit hypotheses. -/
namespace Proof06
noncomputable section
open Set Filter Topology Relation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sufficient local ODE facts. The first is supplied by the short-time
flow for the particular constant input b. The second follows from continuous
dependence along one existing compact segment. -/
structure FlowFacts (F : E →L[ℝ] E →L[ℝ] E) (B : Submodule ℝ E) : Prop where
  short : ∀ y, ∀ b ∈ B, ∃ (φ : E × ℝ → E) (L : E × ℝ →L[ℝ] E),
    ContDiffAt ℝ 2 φ (y,0) ∧ φ (y,0) = y ∧ HasFDerivAt φ L (y,0) ∧
    (∀ z, L (z,0) = z) ∧ L (0,1) = F y y + b ∧
    ∀ᶠ u in 𝓝 (y,(0:ℝ)), 0 < u.2 → Piece F B u.1 (φ u)
  stability : ∀ {x y}, Piece F B x y → ∀ V ∈ 𝓝 y,
    ∀ᶠ z in 𝓝 x, ∃ w ∈ V, Piece F B z w

variable {F : E →L[ℝ] E →L[ℝ] E} {B : Submodule ℝ E} {x y : E}

theorem stable_word (flow : FlowFacts F B) (h : Reach F B x y) :
    ∀ V ∈ 𝓝 y, ∀ᶠ z in 𝓝 x, ∃ w ∈ V, Reach F B z w := by
  induction h with
  | single a =>
    intro V hv
    filter_upwards [flow.stability a V hv] with z hz
    obtain ⟨w,hw,hzw⟩ := hz
    exact ⟨w,hw,.single hzw⟩
  | tail _ a ih =>
    intro V hv
    filter_upwards [ih _ (flow.stability a V hv)] with z hz
    obtain ⟨u,⟨w,hw,huw⟩,hzu⟩ := hz
    exact ⟨w,hw,.tail hzu huw⟩

private theorem small {V : Set E} (hv : V ∈ 𝓝 (0:E)) (x : E) :
    ∃ c : ℝ, 0 < c ∧ c • x ∈ V := by
  have h : ContinuousAt (fun c : ℝ => c • x) 0 := continuousAt_id.smul continuousAt_const
  have hs : ∀ᶠ c : ℝ in 𝓝 0, c • x ∈ V := h (by simpa)
  have hp : ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  exact (hp.and (hs.filter_mono nhdsWithin_le_nhds)).exists

theorem global_of_nhds (h : {y | Reach F B 0 y} ∈ 𝓝 (0:E)) : ∀ x y, Reach F B x y := by
  have from_zero (y : E) : Reach F B 0 y := by
    obtain ⟨c,hc,hcy⟩ := small h y
    simpa only [smul_zero,inv_smul_smul₀ hc.ne'] using
      scale_reach (show Reach F B 0 (c • y) from hcy) (inv_pos.mpr hc)
  intro x y
  have back : Reach F B x 0 := by simpa using reflect_reach (from_zero (-x))
  exact back.trans (from_zero y)

variable [FiniteDimensional ℝ E]

/-- A subspace invariant under the quadratic drift and containing all
inputs must be the full space if the forward closure contains an open set. -/
theorem saturated_of_open {O : Set E} (ho : IsOpen O) (hne : O.Nonempty)
    (hf : O ⊆ closure {y | Reach F B 0 y})
    (S : Submodule ℝ E) (hi : B ≤ S) (hs : ∀ v ∈ S, F v v ∈ S) : S = ⊤ := by
  have sub : {y | Reach F B 0 y} ⊆ (S : Set E) :=
    fun _ h => invariant_reach h hi hs S.zero_mem
  have os := hf.trans (closure_minimal sub S.closed_of_finiteDimensional)
  obtain ⟨x,hx⟩ := hne
  have h0 : (S : Set E) ∈ 𝓝 (0:E) := by
    have h : ContinuousAt (fun t : E => x + t) 0 := continuousAt_const.add continuousAt_id
    have a : x + 0 ∈ O := by simpa
    filter_upwards [h (ho.mem_nhds a)] with y hy
    have m : x + y ∈ S := os hy
    simpa using S.sub_mem m (os hx)
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨c,hc,hcy⟩ := small h0 y
  simpa only [inv_smul_smul₀ hc.ne'] using S.smul_mem c⁻¹ (show c • y ∈ S from hcy)

/-- Common open overlap gives global exact finite positive-time words
for bilinear-diagonal drift, under the two local ODE facts. -/
theorem exact_of_overlap (flow : FlowFacts F B) {O : Set E}
    (ho : IsOpen O) (hne : O.Nonempty) (hf : O ⊆ closure {y | Reach F B 0 y})
    (hb : O ⊆ closure {y | Reach F B y 0}) : ∀ x y, Reach F B x y := by
  let P := {y | Reach F B 0 y}
  have hne' : (P ∩ O).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,hr⟩ := mem_closure_iff_nhds.mp (hf hx) O (ho.mem_nhds hx)
    exact ⟨y,hr,hy⟩
  have push (y : E) (hy : y ∈ P ∩ O) (b : E) (bb : b ∈ B) :
      Push (P ∩ O) y (F y y + b) := by
    apply Push.inter_open _ ho hy.2
    obtain ⟨φ,L,d,e,a,i,j,k⟩ := flow.short y b bb
    refine ⟨φ,L,d,e,a,i,j,?_⟩
    filter_upwards [k] with u hu
    exact fun hp ht => TransGen.tail hp (hu ht)
  obtain ⟨x,hx⟩ := actual_interior hne' F B (saturated_of_open ho hne hf) push
  obtain ⟨y,hy,hret⟩ := mem_closure_iff_nhds.mp (hb (interior_subset hx).2)
    (interior (P ∩ O)) (isOpen_interior.mem_nhds hx)
  have hn : P ∈ 𝓝 y :=
    mem_of_superset (mem_interior_iff_mem_nhds.mp hy) inter_subset_left
  have rev : Reach F B 0 (-y) := by simpa using reflect_reach hret
  have neg : {z | -z ∈ P} ∈ 𝓝 (-y) := continuousAt_neg (by simpa using hn)
  have st := stable_word flow rev _ neg
  apply global_of_nhds
  have n : Tendsto (fun z : E => -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_neg (x := (0:E))).tendsto
  filter_upwards [n.eventually st] with z hz
  obtain ⟨w,hw,hw'⟩ := hz
  have r : Reach F B (-w) z := by simpa using reflect_reach hw'
  exact TransGen.trans hw r

end
end Proof06
