import CoulombR12.DatedPin.Change
import CoulombR12.MarkPins.Lag

/-! A pin with zero offset determines a common launch. Reflection costs a factor of two. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

open CoulombR3.Section2.Background MarkPins
variable {a s t u C D M r : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
attribute [local irreducible] Density.move

lemma admission {v : R3} (hs : s ∈ Icc 0 T) (b : ‖v‖ ≤ Q)
    (sig : signal F J p (child F s z (0,v)) z)
    (o : enlarged J p ⊆ K)
    (g : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖F.toDensity.move 0 t x‖ < R) :
    recordPin F.toDensity (z,s,v) ∈
      visit F.toDensity K R (Initial.lag F/2) (widen F p) (2*growth F.toDensity*Q) := by
  let w := child F s z (0,v)
  obtain ⟨m,t,ht,l,a⟩ := distant sig s
  have lz : z ∈ K := by
    obtain ⟨x,y,f,_,i⟩ := sig
    exact o ⟨y,f.2.1,i⟩
  have lw : w ∈ K := o m
  have h := g s hs w lw
  have k := g s hs z lz
  have d : (F.toDensity.move 0 s w).2 = (F.toDensity.move 0 s z).2+v :=
    congrArg Prod.snd (child_at F z (0,v) hs)
  have cw : ‖(F.toDensity.move 0 s z).2+v‖ < R := by
    rw [← d]
    exact (norm_snd_le _).trans_lt h
  have dom : recordPin F.toDensity (z,s,v) ∈ domain T R :=
    ⟨⟨hs,mem_ball_zero_iff.mpr ((norm_fst_le (F.toDensity.move 0 s z)).trans_lt k)⟩,
      mem_ball_zero_iff.mpr cw,mem_ball_zero_iff.mpr
        ((norm_snd_le (F.toDensity.move 0 s z)).trans_lt k)⟩
  refine ⟨dom,?_⟩
  rw [recover F.toDensity hs]
  refine ⟨lw,lz,?_,t,ht,l,?_⟩
  case refine_2 => simpa only [gap,Force.zero_go,child] using a
  intro r hr
  have j : dist ((0 : Force T).go F.toDensity 0 s w) (F.toDensity.move 0 s z) ≤ Q := by
    rw [Force.zero_go,show w = child F s z (0,v) from rfl,child_dist F z (0,v) hs,Prod.norm_def]
    exact max_le (by simpa using (norm_nonneg _).trans b) b
  have aj := all_times (H:=(0:Force T)) (P:=F.toDensity) (u:=s) (z:=w) (w:=z)
    (Q:=Q) (by rw [Force.cost_zero]; exact (norm_nonneg _).trans b) hs j hr
  rw [Force.zero_go,Prod.dist_eq] at aj
  exact (le_max_right ..).trans aj

def reflected (P : Density T) (y : Pin) := recordPin P (y.1,|y.2.1|,y.2.2)

theorem reflection (P : Density T) (S : Set Seed) :
    volume (reflected P ⁻¹' S) ≤ 2 * volume S := by
  let f (y : Pin) : Pin := (y.1,-y.2.1,y.2.2)
  have m : MeasurePreserving f volume volume :=
    (MeasurePreserving.id (volume : Measure PhasePoint)).prod
      ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id (volume : Measure R3)))
  have e : reflected P ⁻¹' S ⊆ (recordPin P ⁻¹' S) ∪ ((recordPin P ∘ f) ⁻¹' S) := by
    intro y h
    change recordPin P (y.1,|y.2.1|,y.2.2) ∈ S at h
    rcases le_total 0 y.2.1 with i|i
    · rw [abs_of_nonneg i] at h
      exact Or.inl h
    rw [abs_of_nonpos i] at h
    exact Or.inr h
  rw [two_mul]
  exact (measure_mono e).trans ((measure_union_le ..).trans
    (add_le_add ((preserves P).measure_preimage_le S) (((preserves P).comp m).measure_preimage_le S)))

end
end CoulombR12.DatedPin
