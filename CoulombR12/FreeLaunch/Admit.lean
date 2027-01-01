import CoulombR12.FreeLaunch.Register

/-! The history-free Borel predicate is necessary for every completion. It only tests launches with separated, nonnegative dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open LaunchTest (ordinary test event passing last buffer tolerance)
open Returns (growth growth_pos)
open Exceptional (good Curve)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ}

variable (b₀ : Rules F C n) (i j : Bin n C)

def date {a T : ℝ} (i : Bin n C) (s : ℝ) :=
  s ∈ Icc (-a) T ∧ (0 ≤ s ∨ |s| ≤ C*(i.p/i.q))

def ready (x y z : PhasePoint) (s t : ℝ) :=
  s < 0 ∨ t < 0 ∨ |t-s| < b₀.d ∨
    y ∈ b₀.K ∧ Target b₀ z ∧ score b₀ x s ≤ tolerance n

def admitted (x y z : PhasePoint) (s t : ℝ) :=
  date (a:=a) (T:=T) i s ∧ date (a:=a) (T:=T) j t ∧ ready b₀ x y z s t

lemma from_prefix
    (h : date (a:=a) (T:=T) i s) (k : date (a:=a) (T:=T) j t)
    (launch : 0 ≤ s → 0 ≤ t → b₀.d ≤ |t-s| →
      y ∈ b₀.K ∧ Target b₀ z ∧ FollowsPrefix b₀ x s) :
    admitted b₀ i j x y z s t := by
  refine ⟨h,k,?_⟩
  rcases lt_or_ge s 0 with l|l
  · exact Or.inl l
  rcases lt_or_ge t 0 with r|r
  · exact Or.inr (Or.inl r)
  rcases lt_or_ge |t-s| b₀.d with g|g
  · exact Or.inr (Or.inr (Or.inl g))
  obtain ⟨d,v,w⟩ := launch l r g
  exact Or.inr (Or.inr (Or.inr ⟨d,v,pass b₀ w⟩))

lemma date_m {Ω : Type*} [MeasurableSpace Ω] (a T : ℝ) {f : Ω → ℝ}
    (v : Measurable f) : MeasurableSet {w | date (a:=a) (T:=T) i (f w)} :=
  (measurableSet_Icc.preimage v).inter ((measurableSet_le measurable_const v).union
    (measurableSet_le v.abs measurable_const))

lemma admitted_m {Ω : Type*} [MeasurableSpace Ω]
    {X Y Z : Ω → PhasePoint} {S U : Ω → ℝ}
    (x : Measurable X) (y : Measurable Y) (z : Measurable Z)
    (s : Measurable S) (t : Measurable U) :
    MeasurableSet {w | admitted b₀ i j (X w) (Y w) (Z w) (S w) (U w)} :=
  (date_m i a T s).inter ((date_m j a T t).inter
    ((measurableSet_lt s measurable_const).union
      ((measurableSet_lt t measurable_const).union
        ((measurableSet_lt (t.sub s).abs measurable_const).union
          ((b₀.closed.measurableSet.preimage y).inter (((target_m b₀).preimage z).inter
            (measurableSet_le ((score_m b₀).comp (x.prodMk s)) measurable_const)))))))

lemma hit (h : admitted b₀ i j x y z s t) (l : 0 ≤ s) (r : 0 ≤ t)
    (g : b₀.d ≤ |t-s|) (fi : LaunchPrice.fine i) (fj : LaunchPrice.fine j)
    (first : coast F s x - coast F s y ∈ Lag.box (C*i.p) (C*i.q))
    (second : coast F t y - coast F t z ∈ Lag.box (C*j.p) (C*j.q)) :
    Target b₀ z ∧ (y,s) ∈ record b₀ (C*i.p) x z := by
  obtain ⟨a₀,t₀,k⟩ := h
  obtain ⟨ky,tar,pass⟩ := ((k.resolve_left (not_lt.mpr l)).resolve_left
    (not_lt.mpr r)).resolve_left (not_lt.mpr g)
  have hs : s ∈ Icc 0 T := ⟨l,a₀.1.2⟩
  have ht : t ∈ Icc 0 T := ⟨r,t₀.1.2⟩
  have p : dist (F.toDensity.move 0 s y).1 (ordinary F.toDensity x s) ≤ C*i.p := by
    rw [dist_comm,dist_eq_norm]
    rw [CycleVisit.pos F l] at first
    exact (Lag.box_mem.mp first).1
  have move := contact b₀ hs ht g ky ((Lag.box_mem.mp second).1.trans
    (mul_le_mul_of_nonneg_left fj.2 b₀.cp_pos.le))
  have obs := LaunchTest.contact_transfer hs
    (p.trans (mul_le_mul_of_nonneg_left fi.2 b₀.cp_pos.le)) b₀.pin b₀.fit move
  refine ⟨tar,?_,hs,clock b₀ hs pass,obs⟩
  change (F.toDensity.move 0 s y).1-ordinary F.toDensity x s ∈ closedBall (0:R3) (2*(C*i.p))
  rw [mem_closedBall_zero_iff,←dist_eq_norm]
  have c := mul_pos b₀.cp_pos i.pp
  exact p.trans (by linarith)

end
end CoulombR12.FreeLaunch
