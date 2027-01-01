import CoulombR12.IsolatedDate.Slice

/-! Ordinary flights, the relative phase at the isolated encounter, and signed time differences. The entire change of variables preserves volume. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : ℝ}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}
open Returns (Threshold Weights Buffered returnCondition)
open Returns.Chart (Dates Twin)
open ShortPath (integral ratio propagated coefficient)
variable {α β γ ξ η δ κ σ A N R W₁ : ℝ} {K : Set PhasePoint}
  {f : ℝ → ℝ≥0∞} {W : Weights} {μ : Measure PhasePoint} {S₀ : Threshold W μ}
  {z₀ : Twin} {e : Dates} {Δ : V → ℝ}

abbrev Input (V : Type) := (V → ℝ) × Dates × Twin

def launch (F : FlowData a T) (s : ℝ) (z : Twin) : Twin :=
  (coast F s z.1 - coast F s z.2, coast F s z.2)

lemma launch_mp (F : FlowData a T) (s : ℝ) :
    MeasurePreserving (launch F s) volume volume := by
  have j : MeasurePreserving (fun z : Twin => (z.1,z.2-z.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure PhasePoint)).skew_product (g:=fun y x => x-y)
      (measurable_snd.sub measurable_fst) (Eventually.of_forall fun y => (shift_mp y).map_eq)
  have a := (CycleMotion.forward F 0 s).1
  exact Measure.measurePreserving_swap.comp
    (j.comp (Measure.measurePreserving_swap.comp (a.prod a)))

lemma launch_m (F : FlowData a T) : Measurable (uncurry (launch F)) := by
  have h := CycleLocal.orbit_m F.toDensity 0
  have l : Measurable (fun z : ℝ × Twin => coast F z.1 z.2.1) :=
    h.comp (measurable_fst.prodMk measurable_snd.fst)
  have r : Measurable (fun z : ℝ × Twin => coast F z.1 z.2.2) :=
    h.comp (measurable_fst.prodMk measurable_snd.snd)
  exact (l.sub r).prodMk r

lemma launch_b (F : FlowData a T) (s : ℝ) : Bijective (launch F s) := by
  have c : Bijective (coast F s) := (CycleMotion.forward F 0 s).2
  constructor
  · rintro ⟨x,y⟩ ⟨v,w⟩ h
    obtain ⟨l,r⟩ := Prod.mk.inj h
    change coast F s x - coast F s y = coast F s v - coast F s w at l
    rw [show coast F s y = coast F s w from r] at l
    exact Prod.ext (c.1 (sub_left_inj.mp l)) (c.1 r)
  rintro ⟨v,w⟩
  obtain ⟨x,hx⟩ := c.2 (v+w)
  obtain ⟨y,hy⟩ := c.2 w
  exact ⟨(x,y),by simp [launch,hx,hy]⟩

def arrival (t : ℝ) (Δ : V → ℝ) := fun i => Δ i + t

def pack (F : FlowData a T) (w : Input V) : Input V :=
  (arrival w.2.1.2 w.1,w.2.1,launch F w.2.1.1 w.2.2)

lemma pack_b (F : FlowData a T) : Bijective (pack (V:=V) F) := by
  constructor
  · rintro ⟨Δ,e,z⟩ ⟨Δ',e',z'⟩ h
    rcases Prod.mk.inj h with ⟨k,l⟩
    rcases Prod.mk.inj l with ⟨eq,r⟩
    change e = e' at eq
    subst e'
    exact Prod.ext (funext fun i => add_right_cancel (congrFun k i))
      (Prod.ext rfl ((launch_b F e.1).1 r))
  rintro ⟨τ,e,w⟩
  obtain ⟨z,k⟩ := (launch_b F e.1).2 w
  exact ⟨(fun i => τ i - e.2,e,z),by simp [pack,k];funext i;simp [arrival]⟩

variable [Fintype V]

lemma pack_mp (F : FlowData a T) : MeasurePreserving (pack (V:=V) F) volume volume := by
  have g : MeasurePreserving (fun w : Dates × Twin => (w.1,launch F w.1.1 w.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure Dates)).skew_product (g:=fun e z => launch F e.1 z)
      ((launch_m F).comp (measurable_fst.fst.prodMk measurable_snd))
      (Eventually.of_forall fun e => (launch_mp F e.1).map_eq)
  have t : MeasurePreserving (fun w : (Dates × Twin) × (V → ℝ) =>
      (w.1,arrival w.1.1.2 w.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure (Dates × Twin))).skew_product
      (g:=fun e Δ => arrival e.1.2 Δ)
      (Measurable.of_eval fun i =>
        ((measurable_pi_apply i).comp measurable_snd).add measurable_fst.fst.snd)
      (Eventually.of_forall fun e =>
        (measurePreserving_add_right volume (fun _ : V => e.1.2)).map_eq)
  exact Measure.measurePreserving_swap.comp (t.comp (Measure.measurePreserving_swap.comp
    ((MeasurePreserving.id (volume : Measure (V → ℝ))).prod g)))

def frame (F : FlowData a T) : Input V ≃ Input V := Equiv.ofBijective _ (pack_b F)

lemma unpack_m (F : FlowData a T) : Measurable (frame (V:=V) F).symm := by
  let : StandardBorelSpace (V → ℝ) := inferInstance
  let : StandardBorelSpace PhasePoint := inferInstance
  let : StandardBorelSpace Twin := inferInstance
  let : StandardBorelSpace Dates := inferInstance
  let : StandardBorelSpace (Dates × Twin) := inferInstance
  exact CycleMotion.inv_m (frame F) (pack_mp F).measurable

end
end CoulombR12.IsolatedDate
