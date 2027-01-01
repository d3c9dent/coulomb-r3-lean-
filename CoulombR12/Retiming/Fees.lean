import CoulombR12.Retiming.Law

/-! Replacement laws, product restriction and enlarged uniform constants. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type} [Fintype V] [DecidableEq V] {a T C : ℝ} {n : ℕ}
    {b : Frame V a T} {U : Frame.Pulses b C n}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

variable (r : Equivalent U A (Schedule.direct M) p q)
    {Q : Finset (Sym2 V)} {L R : ℝ} {Z : Set PhasePoint}

def gross (ν : V → Measure RoughPin) (M : Finset V) (a T : ℝ) (i : V) :=
  if i ∈ M then flat a T else ν i

def net (ν : V → Measure RoughPin) (M : Finset V) (a T R : ℝ) (i : V) :=
  if i ∈ M then limited a T R else ν i

def limit (a T R K : ℝ) := max K (limited a T R univ).toReal

def fee (R K : ℝ) := max K (constant R)

def total (ν : V → Measure RoughPin) (K : ℝ) :=
  ∀ i, ν i univ ≤ ENNReal.ofReal K

omit [Fintype V] in
lemma sigma [∀ i, IsFiniteMeasure (ν i)] (M : Finset V) (a T : ℝ) (i : V) :
    SigmaFinite (gross ν M a T i) := by unfold gross; split <;> infer_instance

omit [Fintype V] in
lemma finite [∀ i, IsFiniteMeasure (ν i)] (M : Finset V) (a T R : ℝ) (i : V) :
    IsFiniteMeasure (net ν M a T R i) := by unfold net; split <;> infer_instance

omit [Fintype V] in
lemma full_law (ν : V → Measure RoughPin) (M : Finset V) (a T : ℝ) :
    FullLaw M (gross ν M a T) := by
  intro i h
  exact ⟨timeLaw a T,inferInstance,ite_eq_left h⟩

omit [Fintype V] in
lemma mass (M : Finset V) (a T R : ℝ) {K : ℝ} (p : total ν K) :
    total (net ν M a T R) (limit a T R K) := by
  intro i
  unfold net limit
  split
  · exact le_trans (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le
      (ENNReal.ofReal_le_ofReal (le_max_right ..))
  exact (p i).trans (ENNReal.ofReal_le_ofReal (le_max_left ..))

lemma restrict [∀ i, IsFiniteMeasure (ν i)] (s : Set (V → RoughPin)) (me : MeasurableSet s)
    (h : ∀ p ∈ s, ∀ i ∈ M, (p i).2 ∈ box R) :
    (Measure.pi (gross ν M a T)) s = (Measure.pi (net ν M a T R)) s := by
  have sig := sigma (ν:=ν) M a T
  let b : V → Set RoughPin := fun i => if i ∈ M then univ ×ˢ box R else univ
  have d : s ⊆ Set.univ.pi b := by
    intro p m i _
    unfold b
    split
    next y => exact ⟨trivial,h p m i y⟩
    trivial
  have e : (fun i => (gross ν M a T i).restrict (b i)) = net ν M a T R := by
    funext i
    by_cases y : i ∈ M <;> simp [b,net,gross,y,limited]
  conv_rhs => rw [←e,←Measure.restrict_pi_pi,Measure.restrict_apply me,Set.inter_eq_self_of_subset_left d]

open ForceTree (window)
variable {μ : V → Measure R3} {F : FlowData a T} {K₀ : ℝ} {J : SimpleGraph V}

lemma reference (pos : 0 < window F C) (log : 1 ≤ Real.log n) (K : 1 ≤ K₀)
    (free : ∀ i ∈ M, b.ordinary J i)
    (p : Integrals.Laws b J (fun _ => True) C K₀ 3 F n ν μ)
    (prob : ∀ i, IsProbabilityMeasure (μ i)) :
    ∃ μ' : V → Measure R3, (∀ i, IsProbabilityMeasure (μ' i)) ∧
      Integrals.Laws b J (fun _ => True) C (fee (window F C) K₀) 3 F n
        (net ν M a T (window F C)) μ' := by
  let R := window F C
  refine ⟨fun i => if i ∈ M then space R else μ i,?_,?_⟩
  · intro i; dsimp only; split
    · exact spatial pos
    exact prob i
  intro i _ h
  by_cases e : i ∈ M
  · simp only [net,ite_eq_left e]
    refine ⟨(domination a T pos).trans ?_,?_⟩
    · have m : 1 ≤ Real.log n ^ (3:ℝ) := Real.one_le_rpow log (by norm_num)
      have a₁ : constant R ≤ fee R K₀ * Real.log n ^ (3:ℝ) :=
        (le_max_right _ _).trans (le_mul_of_one_le_right
          (zero_le_one.trans (K.trans (le_max_left ..))) m)
      intro s
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal a₁) _
    rintro j ⟨t,rfl,a⟩
    exact (free i e t a).elim
  simp only [net,ite_eq_right e]
  obtain ⟨u,b₁⟩ := p i trivial h
  refine ⟨u.trans ?_,b₁⟩
  have a₁ : K₀ * Real.log n ^ (3:ℝ) ≤ fee R K₀ * Real.log n ^ (3:ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (zero_le_one.trans log) _)
  intro s
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal a₁) _

end
end CoulombR12.Retiming
