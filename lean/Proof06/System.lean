import Proof06.Switch

/-! The actual bilinear-diagonal drift (13). The lower block is a state,
and the range of the additive input is exactly the whole lower block. -/
namespace Proof06.System
noncomputable section
open NormedSpace ContinuousLinearMap

variable {E D H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

private def pair (f : D →L[ℝ] D →L[ℝ] E) (g : D →L[ℝ] D →L[ℝ] H) :
    D →L[ℝ] D →L[ℝ] E × H :=
  ((compL ℝ D E (E × H)) (inl ℝ E H)).comp f +
  ((compL ℝ D H (E × H)) (inr ℝ E H)).comp g

private theorem pair_apply (f : D →L[ℝ] D →L[ℝ] E) (g : D →L[ℝ] D →L[ℝ] H)
    (s t : D) : pair f g s t = (f s t,g s t) := by
  change (f s t,(0:H)) + ((0:E),g s t) = _
  simp

private def times (f g : D →L[ℝ] ℝ) : D →L[ℝ] D →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp f g

abbrev Lower (l : ℕ) := Phase l × (Fin 5 → ℝ)
abbrev State (l : ℕ) (E : Type*) := (E × ℝ × ℝ) × Lower l

variable {l n N : ℕ}

def X : State l E →L[ℝ] E := (fst ℝ _ _).comp (fst ℝ _ _)
def Y : State l E →L[ℝ] ℝ := (fst ℝ _ _).comp ((snd ℝ _ _).comp (fst ℝ _ _))
def Z : State l E →L[ℝ] ℝ := (snd ℝ _ _).comp ((snd ℝ _ _).comp (fst ℝ _ _))
def phase : State l E →L[ℝ] Phase l := (fst ℝ _ _).comp (snd ℝ _ _)
def row (i : Fin 5) : State l E →L[ℝ] ℝ :=
  (proj i).comp ((snd ℝ _ _).comp (snd ℝ _ _))

def input (l : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (State l E) := imageSpace (inr ℝ (E × ℝ × ℝ) (Lower l))

def drift (A : Phase l →L[ℝ] E →L[ℝ] E) (e : E) (r L : E →L[ℝ] ℝ) :
    State l E →L[ℝ] State l E →L[ℝ] State l E :=
  let H₀ : State l E →L[ℝ] State l E →L[ℝ] ℝ := times (r.comp X) (L.comp X)
  let j : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let dx : State l E →L[ℝ] State l E →L[ℝ] E :=
    ((compL ℝ (State l E) ℝ E) j).comp (times (row 0) (row 0) + times Y Z)
      + A.bilinearComp phase X
  let dy := times (row 1) (row 1) - H₀ + times (row 3) Y
  let dz := times (row 2) (row 2) - H₀ + times (row 4) Z
  pair (pair dx (pair dy dz)) 0

variable {A : Phase l →L[ℝ] E →L[ℝ] E} {e : E} {r L : E →L[ℝ] ℝ}

/-- The last five coordinates are p,b,c,v,w in this order. -/
theorem equations (q : State l E) (u : Lower l) :
    drift A e r L q q + ((0:E × ℝ × ℝ),u) =
      (((row 0 q ^ 2 + Y q * Z q) • e + A (phase q) (X q),
        row 1 q ^ 2 - r (X q) * L (X q) + row 3 q * Y q,
        row 2 q ^ 2 - r (X q) * L (X q) + row 4 q * Z q),u) := by
  simp only [drift,pair_apply,zero_apply,Prod.mk_add_mk,add_zero,zero_add,pow_two]
  rfl

variable [CompleteSpace E]

def observe (P : HomogeneousCode l n N)
    (hc : ∀ u v, Commute (A u) (A v)) (he : r e = 1) (hr : ∀ a x, r (A a x) = 0)
    (hg : ∀ t, L (exp ℝ (A t) e) = P.test t) :
    Readout P (drift A e r L) (input l E) E where
  A := A
  e := e
  r := r
  L := L
  x := X
  y := Y
  z := Z
  a := phase
  p := row 0
  b := row 1
  c := row 2
  v := row 3
  w := row 4
  commute := hc
  unit := he
  fixedRow := hr
  identity := hg
  xrow := by
    rintro q _ ⟨u,rfl⟩
    change X (drift A e r L q q + ((0:E × ℝ × ℝ),u)) = _
    rw [equations]; rfl
  yrow := by
    rintro q _ ⟨u,rfl⟩
    change Y (drift A e r L q q + ((0:E × ℝ × ℝ),u)) = _
    rw [equations]; rfl
  zrow := by
    rintro q _ ⟨u,rfl⟩
    change Z (drift A e r L q q + ((0:E × ℝ × ℝ),u)) = _
    rw [equations]; rfl

theorem necessary (P : HomogeneousCode l n N)
    (hc : ∀ u v, Commute (A u) (A v)) (he : r e = 1) (hr : ∀ a x, r (A a x) = 0)
    (hg : ∀ t, L (exp ℝ (A t) e) = P.test t)
    (h : ∀ x y, Reach (drift A e r L) (input l E) x y) :
    ∃ β, P.eval β = 0 :=
  (observe P hc he hr hg).necessary (fun s => ⟨((0,s,0),0),rfl⟩) h

end
end Proof06.System
