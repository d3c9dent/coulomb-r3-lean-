import CoulombR12.Marks.Tests

/-! Running maxima of continuous functions. All endpoints in this
file lie on a fixed physical history. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {Λ : Finset ℝ} {ν ε x : ℝ}

def clip (s t : ℝ) := max 0 (min s t)
theorem clip_eq (h : t ∈ Icc 0 s) : clip s t = t := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem extend {f : ℝ → ℝ} (hs : 0 ≤ s) (c : ContinuousOn f (Icc 0 s)) :
    Continuous (fun t => f (clip s t)) := by
  have a : Continuous (clip s) := by unfold clip; fun_prop
  exact c.comp_continuous a fun _ => ⟨le_max_left ..,max_le hs (min_le_left ..)⟩

theorem running {f F : ℝ → ℝ} (hs : 0 ≤ s) (c : ContinuousOn f (Icc 0 s))
    (max : ∀ t ∈ Icc 0 s, (∃ u ∈ Icc 0 t, f u = F t) ∧ ∀ u ∈ Icc 0 t, f u ≤ F t) :
    ContinuousOn F (Icc 0 s) := by
  let g : ℝ → ℝ → ℝ := fun v t => f (clip s (min t v))
  have k : Continuous ↿g := (extend hs c).comp (continuous_snd.min continuous_fst)
  have b := (isCompact_Icc (a:=(0:ℝ)) (b:=s)).continuous_sSup (f:=g) k
  refine b.continuousOn.congr ?_
  intro t ht
  have large (u : ℝ) (h : u ∈ Icc 0 s) : g t u ≤ F t := by
    have j : min u t ∈ Icc 0 t := ⟨le_min h.1 ht.1,min_le_right ..⟩
    unfold g
    rw [clip_eq (Icc_subset_Icc_right ht.2 j)]
    exact (max t ht).2 _ j
  have h : F t ∈ g t '' Icc 0 s := by
    obtain ⟨u,l,m⟩ := (max t ht).1
    have i := Icc_subset_Icc_right ht.2 l
    exact ⟨u,i,by rw [show g t u = f (clip s (min u t)) from rfl,
      min_eq_left l.2,clip_eq i,m]⟩
  have x : ∀ v ∈ g t '' Icc 0 s, v ≤ F t := by
    rintro _ ⟨v,j,rfl⟩
    exact large v j
  exact le_antisymm (le_csSup ⟨F t,x⟩ h) (csSup_le ⟨_,h⟩ x)

theorem magnitude_cont (hP : IsPhysicalSystem B S w s P) (i j : Fin n) :
    ContinuousOn (magnitude B P i j) (Icc 0 P.t₁) := by
  have st := hP.2.2.2.1
  exact running (hP.1.trans_eq st.symm)
    ((continuousOn_bulkRemainderIntegral hP i {j}).norm.mono (Icc_subset_Icc_right st.le))
    (fun _ h => Individual.size hP i j h.1 h.2)

theorem signal_cont (hP : IsPhysicalSystem B S w s P) (e : LocalEdge P) :
    ContinuousOn (signal B e) (Icc 0 P.t₁) :=
  (magnitude_cont hP _ _).add (magnitude_cont hP _ _)

theorem top_cont (h0 : P.t₀ = 0) (e : LocalEdge P) :
    ContinuousOn (top e) (Icc 0 P.t₁) := by
  have g := trace h0 e
  refine running g.time g.cont_height ?_
  intro t ht
  exact ⟨⟨_,(g.crop ht).first_mem,rfl⟩,fun _ l => (g.crop ht).maximum l⟩

end Passages.Marks
end
end CoulombR12
