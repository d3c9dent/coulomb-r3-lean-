import CoulombR12.PinRate.Bound

/-! Both inverse flow restrictions for a translated launch, in either orientation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MeasuredDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Background
open Passages Returns
open KeplerVolume (Sample clock)
open TreeVolume (pre)
open DatedForce (data launch phases arrange)
open Returns.Chart (gap multiplier)
variable {T a t p q Q d N A v C : ℝ} {P : Density T} {H : Force T}
    {K : Set PhasePoint} {o : Bool} {x y u z : R3}

/-- The sample is an absolute phase and a child-minus-parent pin.
The translation is chosen before visiting the second time. -/
def pin (t : ℝ) (x u y z : R3) : Sample := ((x,u),t,y,z-u)

lemma read (x u y z : R3) (h : t ∈ Icc 0 T) :
    phases false (pin t x u y z) = ((x,u),(x+y,z)) ∧
    phases true (pin t x u y z) = ((x+y,z),(x,u)) := by
  simp [phases,TreeVolume.pre,arrange,pin,min_eq_right h.1,Prod.mk_add_mk]

lemma from_parent (h : t ∈ Icc 0 T) :
    data P H false (pin t x u y z) = (H.go P t 0 (x,u),P.move t 0 (x+y,z)) := by
  rw [data,(read x u y z h).1]
  simp [launch,pin,clock,min_eq_right h.2,max_eq_left h.1]

lemma from_child (h : t ∈ Icc 0 T) :
    data P H true (pin t x u y z) = (H.go P t 0 (x+y,z),P.move t 0 (x,u)) := by
  rw [data,(read x u y z h).2]
  simp [launch,pin,clock,min_eq_right h.2,max_eq_left h.1]

/-- In either orientation the two launch restrictions are simultaneous,
including the preimage of the prescribed force on its own branch. -/
theorem preimages (h : t ∈ Icc 0 T)
    (seen : RelativeDate.Seen P H o K d q N (pin t x u y z)) :
    (if o then P.move t 0 (x,u) else H.go P t 0 (x,u)) ∈ K ∧
    (if o then H.go P t 0 (x+y,z) else P.move t 0 (x+y,z)) ∈ K := by
  obtain ⟨_,_,_,b,c,_⟩ := seen
  cases o
  · rw [from_parent h] at b c
    exact ⟨b,c⟩
  · rw [from_child h] at b c
    exact ⟨c,b⟩

theorem both (h : t ∈ Icc 0 T)
    (seen : RelativeDate.Seen P 0 o K d q N (pin t x u y z)) :
    P.move t 0 (x,u) ∈ K ∧ P.move t 0 (x+y,z) ∈ K := by
  simpa using preimages h seen

end
end CoulombR12.MeasuredDetails
