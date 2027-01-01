import CoulombR12.Convergence.Evolution
import CoulombR12.Convergence.Paths

/-! Common measurable event and joint conclusions. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

open CoulombR3.Section2.Background
open CoulombR3.Section4.MeanField (Evolution power_mono tv_mono)
open CoulombR12

namespace CoulombR12
open CoulombR12.Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : IntervalBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {P : Density T} {G : FlowData a T}
    {ρ σ : Measure PhasePoint} {A M H : ℝ} {I : Picard.Initial}

lemma combine_one (B : IntervalBackground) (jnt : Continuous (uncurry B.Φ))
    (h : Rates.Good B A l ε x) (v : Energy.Limits B ε x)
    (low : c ≤ l) (ls : c ≤ spacing B/2)
    (up : A ≤ C) (us : upperConst B ≤ C) :
    (ofInterval B jnt).Good ε c C x := by
  have w := Energy.Limits.weaken v ls us
  refine ⟨h.init,label_mean h,fun t ht i => (h.phase _ ht i).trans up,?_,
    fun t ht => ⟨(w t ht).1,(w t ht).2.1⟩,v.2⟩
  intro t ht i j ne
  exact (div_le_div_of_nonneg_right low (Nat.cast_nonneg n)).trans (h.apart _ ht i j ne)

/-- There is one measurable event simultaneously proving the stronger
integrated-force estimate, and parts (i) and (ii). -/
def Simultaneous (B : IntervalBackground) (jnt : Continuous (uncurry B.Φ)) (ε : ℝ) :=
  ∃ A l c C d : ℝ, 0 < A ∧ 0 < l ∧ 0 < c ∧ 0 < C ∧ 0 < d ∧
    Energy.Success B
      (fun _ x => Rates.Good B A l ε x ∧ (ofInterval B jnt).Good ε c C x) C d ∧
    (ofInterval B jnt).TotalVariation ε C d

lemma simultaneous (B : IntervalBackground) (jnt : Continuous (uncurry B.Φ)) (ap : 0 < A) (lp : 0 < l)
    (h : High B (fun _ x => Rates.Good B A l ε x ∧
      Energy.Limits B ε x))
    (v : ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ Marginal.TVRate B ε C d) :
    Simultaneous B jnt ε := by
  obtain ⟨w,b,wp,bp,s⟩ := Energy.success h
  obtain ⟨L,r,Lp,rp,tv⟩ := v
  let c := min l (spacing B/2)
  let C := max (max w L) (max A (upperConst B))
  have p : w ≤ C := le_max_of_le_left (le_max_left ..)
  have q : L ≤ C := le_max_of_le_left (le_max_right ..)
  have u : A ≤ C := le_max_of_le_right (le_max_left ..)
  have z : upperConst B ≤ C := le_max_of_le_right (le_max_right ..)
  refine ⟨A,l,c,C,min b r,ap,lp,lt_min lp (half_pos (spacing_pos _)),wp.trans_le p,
    lt_min bp rp,?_,tv_mono (F:=ofInterval B jnt) tv Lp.le q (min_le_right ..) le_rfl⟩
  intro n np
  obtain ⟨E,m,j,v⟩ := s n np
  refine ⟨E,m,(sub_le_sub_left (power_mono np wp.le p (min_le_left ..)) _).trans j,?_⟩
  intro x hx
  obtain ⟨g,hg⟩ := v x hx
  exact ⟨g,combine_one B jnt g hg (min_le_left ..) (min_le_right ..) u z⟩

lemma transfer (B : IntervalBackground) (jnt : Continuous (uncurry B.Φ))
    (h : Simultaneous B jnt ε)
    (u : ∀ p : ℝ, 1 ≤ p → p < 3 → Energy.Vanishes B (fun _ => Energy.peak B) p)
    (v : ∀ k : ℕ, Marginal.Fixed B k) : (ofInterval B jnt).Outcome ε := by
  obtain ⟨A,l,c,C,d,_,_,cp,Cp,dp,s,tv⟩ := h
  refine ⟨⟨c,C,d,cp,Cp,dp,?_,tv⟩,u,fun k => ⟨(v k).2.2,(v k).1,(v k).2.1⟩⟩
  intro n np
  obtain ⟨E,m,b,w⟩ := s n np
  exact ⟨E,m,b,fun x hx => (w x hx).2⟩

theorem joined (G : FlowData a T) (P : Density T) (fit : P.f = G.f)
    (ep : 0 < ε) (small : ε < 1/12) (input : Rates.Input G ε) :
    Simultaneous G.extended G.joint ε ∧ (ofFlow G).Outcome ε := by
  obtain ⟨A,l,ap,lp,h⟩ := input
  have w := Energy.limits_high G ep small ap h
  have m := Marginal.from_rates G P fit ep small h
  have s := simultaneous G.extended G.joint ap lp (h.both w) m.1
  exact ⟨s,transfer G.extended G.joint s
    (fun _ p1 p3 => Energy.peak_vanishes G small w p1 p3) m.2⟩

theorem short_interval (P : Density T)
    (ha : 0 < a) (hat : a ≤ T) (ht : T ≤ 1)
    (budget : ∫ t in Icc 0 T, (t+a)*P.D₀ t ≤ 1/16) :
    ∃ G : FlowData a T, G.f = P.f ∧ G.E = selfField P.f ∧ (ofFlow G).Valid12 P ∧
    ∀ ε : ℝ, 0 < ε → ε < 1/12 →
      Simultaneous G.extended G.joint ε ∧ (ofFlow G).Outcome ε := by
  let G : FlowData a T := ⟨P,ha,hat,ht⟩
  exact ⟨G,rfl,rfl,ofFlow_valid G P rfl rfl,fun _ ep sm =>
    joined G P rfl ep sm (Rates.small G ep budget)⟩

end CoulombR12
end
