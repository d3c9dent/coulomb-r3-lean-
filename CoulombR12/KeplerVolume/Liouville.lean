import CoulombR12.KeplerVolume.Bound

/-! Phase-volume comparison for arbitrary sets of true Kepler solutions on a finite interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}

theorem tendsto_run (K : KeplerSolution) (ha : a ∈ Icc 0 K.T) (hb : b ∈ Icc 0 K.T) :
    Tendsto (fun m => run K.N (b-a) m (state K a)) atTop (𝓝 (state K b)) := by
  obtain ⟨ρ,p,lo⟩ := compact K
  refine Metric.tendsto_nhds.mpr ?_
  intro r rp
  have y : 0 < shield K ρ (b-a) := Real.exp_pos _
  let ε := min ρ r / shield K ρ (b-a)
  have ep : 0 < ε := by unfold ε;positivity
  have eq : ε * shield K ρ (b-a) = min ρ r := div_mul_cancel₀ _ y.ne'
  obtain ⟨δ,dp,u,d⟩ := accuracy K ep
  have q : Tendsto (fun m : ℕ => (b-a)/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have q₁ : ∀ᶠ m : ℕ in atTop, |(b-a)/(m:ℝ)| < δ := by
    simpa only [abs_zero] using q.abs.eventually (gt_mem_nhds (by simpa only [abs_zero] using dp :
      |(0:ℝ)| < δ))
  filter_upwards [q₁,eventually_gt_atTop (0:ℕ)] with m small pos
  have l := last a b pos
  have k := induction_bound (m:=m) (h:=(b-a)/m) ha (by rwa [l]) p lo ep
    (small.le.trans u) (fun x hx z hz t => d x hx z hz (t.trans_lt small))
      (by rw [l,eq];exact min_le_left ..) le_rfl
  rw [l,eq] at k
  rw [dist_eq_norm]
  exact (lt_add_of_pos_right _ ep).trans_le (k.trans (min_le_right ..))

theorem transfer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] {μ : Measure X} {ν : Measure Y} [ν.OuterRegular]
    {S : Set X} {V : Set Y} {f : ℕ → X → Y}
    (p : ∀ i, MeasurePreserving (f i) μ ν)
    (q : ∀ x ∈ S, ∃ y ∈ V, Tendsto (fun m => f m x) atTop (𝓝 y)) :
    μ S ≤ ν V := by
  by_contra! h
  obtain ⟨U,s,o,c⟩ := V.exists_isOpen_lt_of_lt _ h
  let T := fun i : ℕ => {x | ∀ m ≥ i, f m x ∈ U}
  have l : Monotone T := fun _ _ a _ v i g => v _ (a.trans g)
  have a : S ⊆ ⋃ i, T i := by
    intro x hx
    obtain ⟨y,i,d⟩ := q x hx
    exact mem_iUnion.mpr (eventually_atTop.1 (d.eventually (o.mem_nhds (s i))))
  apply c.not_ge
  refine (measure_mono a).trans ?_
  rw [l.measure_iUnion]
  exact iSup_le fun i => (measure_mono (show T i ⊆ f i ⁻¹' U from
    fun x u => u i le_rfl)).trans ((p i).measure_preimage_le U)

theorem transport {S : Set PhasePoint} (a b N : ℝ)
    (g : ∀ x ∈ S, ∃ K : KeplerSolution, K.N = N ∧ a ∈ Icc 0 K.T ∧ b ∈ Icc 0 K.T ∧
      state K a = x ∧ state K b ∈ E) : volume S ≤ volume E := by
  apply transfer (run_vol N (b-a))
  intro x hx
  obtain ⟨K,rfl,v,w,rfl,k⟩ := g x hx
  exact ⟨_,k,tendsto_run K v w⟩

end
end CoulombR12.KeplerVolume
