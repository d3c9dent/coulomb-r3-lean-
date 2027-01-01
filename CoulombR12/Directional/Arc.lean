import CoulombR12.Directional.Quotient

/-! Gluing local H¹ representatives and their weak derivatives. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Directional
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000

variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

/-- Local H¹ paths use a primitive based at an arbitrary lower endpoint. -/
structure Arc (f u : ℝ → R3) (a b : ℝ) : Prop where
  le : a ≤ b
  cont : ContinuousOn f (Icc a b)
  vel : Square u a b
  eq : ∀ t ∈ Icc a b, (∫ s in a..t, u s) = f t - f a

theorem Arc.smooth (ab : a ≤ b) (cf : ContinuousOn f (Icc a b))
    (cu : ContinuousOn u (Icc a b)) (df : ∀ t ∈ Ioo a b, HasDerivAt f (u t) t) :
    Arc f u a b := by
  refine ⟨ab,cf,Square.of_cont (by rw [uIcc_of_le ab]; exact cu),?_⟩
  intro t ht
  have i : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (cf.mono i)
    (fun _ r => df _ ⟨r.1,r.2.trans_le ht.2⟩) ((cu.mono i).intervalIntegrable_of_Icc ht.1)

def splice (b : ℝ) (f g : ℝ → R3) (t : ℝ) := if t ≤ b then f t else g t

theorem Square.change (q : Square u a b) (ab : a ≤ b) (e : EqOn u i (Ioo a b)) :
    Square i a b := by
  have k : EqOn u i (uIoo a b) := by rw [uIoo_of_le ab];exact e
  exact ⟨q.int.congr_uIoo k,q.sq.congr_uIoo fun t ht => by dsimp only;rw [k ht]⟩

theorem Arc.left (x : Arc f u a b) (g i : ℝ → R3) : Arc (splice b f g) (splice b u i) a b := by
  have e : EqOn (splice b f g) f (Icc a b) := fun _ ht => ite_eq_left ht.2
  refine ⟨x.le,x.cont.congr e,x.vel.change x.le (fun _ ht => (ite_eq_left ht.2.le).symm),?_⟩
  intro t ht
  rw [e ht,e (left_mem_Icc.mpr x.le),← x.eq _ ht]
  exact intervalIntegral.integral_congr_Ioo_of_le ht.1 (fun _ h => ite_eq_left (h.2.le.trans ht.2))

theorem Arc.right (y : Arc g i b c) (e : f b = g b) (u : ℝ → R3) :
    Arc (splice b f g) (splice b u i) b c := by
  have k : EqOn (splice b f g) g (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with p|p
    · subst t; simp [splice,e]
    exact ite_eq_right p.not_ge
  refine ⟨y.le,y.cont.congr k,y.vel.change y.le (fun _ ht => (ite_eq_right ht.1.not_ge).symm),?_⟩
  intro t ht
  rw [k ht,k (left_mem_Icc.mpr y.le),← y.eq _ ht]
  exact intervalIntegral.integral_congr_Ioo_of_le ht.1 (fun _ h => ite_eq_right h.1.not_ge)

theorem Arc.across (x : Arc f u a b) (y : Arc f u b c) : Arc f u a c := by
  have z : Icc a b ∪ Icc b c = Icc a c := Icc_union_Icc_eq_Icc x.le y.le
  refine ⟨x.le.trans y.le,z ▸ x.cont.union_of_isClosed y.cont isClosed_Icc isClosed_Icc,x.vel.join y.vel,?_⟩
  intro t ht
  rcases le_total t b with h|h
  · exact x.eq _ ⟨ht.1,h⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals x.vel.int
      (y.vel.restrict le_rfl h ht.2).int,x.eq _ (right_mem_Icc.mpr x.le),y.eq _ ⟨h,ht.2⟩]
  abel

theorem Arc.join (x : Arc f u a b) (y : Arc g i b c) (e : f b = g b) :
    Arc (splice b f g) (splice b u i) a c :=
  (x.left _ _).across (y.right e _)

end
end CoulombR12.Directional
