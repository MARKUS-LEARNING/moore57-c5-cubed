import RegularSpread.Main

namespace RegularSpread
open Module

/-- The bilinear form of the Klein quadric `x₀x₁ + x₂x₃ + x₄x₅ = 0` over the field with 7
elements. Its points are the lines of PG(3,7), and two lines meet exactly when their points are
orthogonal. `klein x x` is twice the quadratic form. -/
def klein : LinearMap.BilinForm F (Fin 6 → F) :=
  LinearMap.mk₂ F (fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 5 + x 5 * y 4)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

lemma klein_apply (x y : Fin 6 → F) : klein x y =
    x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 5 + x 5 * y 4 := rfl

lemma klein_symm (x y : Fin 6 → F) : klein x y = klein y x := by
  rw [klein_apply, klein_apply]; ring

lemma klein_left (x : Fin 6 → F) (h : ∀ y, klein x y = 0) : x = 0 := by
  have h0 := h (Pi.single 0 1)
  have h1 := h (Pi.single 1 1)
  have h2 := h (Pi.single 2 1)
  have h3 := h (Pi.single 3 1)
  have h4 := h (Pi.single 4 1)
  have h5 := h (Pi.single 5 1)
  simp [klein_apply, Pi.single_apply] at h0 h1 h2 h3 h4 h5
  funext i; fin_cases i <;> simp [*]

lemma klein_nondegenerate : klein.Nondegenerate :=
  ⟨klein_left, fun y h => klein_left y fun x => by rw [klein_symm]; exact h x⟩

/-- **Regular spreads cannot give a degree 57 Moore graph on the lines of PG(3,7).**
There is no way to attach to each point of the Klein quadric an anisotropic plane (a regular
spread) so that the intersection rules of a Moore graph hold. -/
theorem no_regular_spread_assignment (L : (Fin 6 → F) → Submodule F (Fin 6 → F)) :
    ¬ Rules klein L := fun R =>
  R.impossible klein_symm klein_nondegenerate (by simp)
    ⟨Pi.single 0 1, by simp, by simp [klein_apply, Pi.single_apply]⟩

end RegularSpread

#print axioms RegularSpread.no_regular_spread_assignment
