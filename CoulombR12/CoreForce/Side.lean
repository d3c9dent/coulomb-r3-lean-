import CoulombR12.CoreForce.Total
import CoulombR12.CoreForce.Field

/-! At the measured datum both members have a prescribed flight with opposite forcing. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoreForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move Returns.Force.go
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (mass impulseError)
open CoreEstimate (Input Motion ActualPair inner)
open Prescribed (spent distance)
variable {β : ℝ} (d : Input cal f β C₇ s H G)
    {Y : IsolatedPair} (l : ActualPair B e G Y)
    (m : Motion B cal f s β K) (ss : f.ss ≤ 1)

open Prescribed (Recipe strike strike_int)

set_option maxHeartbeats 300000
open Returns (Force)
open SignedFlight (charge Side)
variable {U : Force T} {ε : ℝ}

def orient (o : Bool) (U : Force T) : Force T :=
  if o then ⟨fun x => -U.g x,U.int.neg⟩ else U

lemma orient_cost (o : Bool) (U : Force T) : (orient o U).cost = U.cost := by
  cases o <;> simp [orient,Force.cost]

lemma difference {f g : ℝ → R3} (fi : IntegrableOn f (Icc 0 T))
    (gi : IntegrableOn g (Icc 0 T)) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖(∫ x in s..t, f x) - ∫ x in s..t, g x‖ ≤ distance T f g := by
  have sub := uIcc_subset_Icc hs ht
  rw [←intervalIntegral.integral_sub (fi.mono_set sub).intervalIntegrable
    (gi.mono_set sub).intervalIntegrable]
  exact Coordinates.cost_on sub measurableSet_Icc (fi.sub gi) (fi.sub gi).norm
    (fun _ _ => le_rfl)

lemma residual_le (ph : Actual F.base P) (sig : signal F.base e P.t₁ ≤ G)
    (side : Side e i j) (r : ∀ s ∈ Icc 0 P.t₁, ∀ t ∈ Icc 0 P.t₁,
      ‖(∫ x in s..t, bulkPairForce P i j x) - ∫ x in s..t, U.g x‖ ≤ D) :
    Small F P i U (2*G+D) := by
  intro s hs t ht
  have sub := uIcc_subset_Icc hs ht
  have ig := ((SignedFlight.charge_cont ph i).mono sub).intervalIntegrable (μ:=volume)
  have iu := (U.int.mono_set (sub.trans (Icc_subset_Icc_right ph.stop))).intervalIntegrable
  unfold residual
  rw [intervalIntegral.integral_sub ig iu]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (SignedFlight.gap ph side sig hs ht) (r _ hs _ ht))

lemma two (ph : Actual F.base P) (sig : signal F.base e P.t₁ ≤ G) (side : Side e i j)
    (r : ∀ s ∈ Icc 0 P.t₁, ∀ t ∈ Icc 0 P.t₁,
      ‖(∫ x in s..t, bulkPairForce P e.left e.right x) - ∫ x in s..t, U.g x‖ ≤ D) :
    ∃ o, Small F P i (orient o U) (2*G+D) := by
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨false,residual_le (U:=U) ph sig (j:=e.right) (Or.inl ⟨rfl,rfl⟩) r⟩
  refine ⟨true,residual_le (U:=orient true U) (j:=e.left) ph sig (Or.inr ⟨rfl,rfl⟩) ?_⟩
  intro s hs t ht
  have h (u) : bulkPairForce P e.right e.left u = -bulkPairForce P e.left e.right u := by
    rw [bulkPairForce,bulkPairForce,← neg_sub (P.x e.left u),coulombK_neg,smul_neg]
  simp only [orient,↓reduceIte,h,intervalIntegral.integral_neg,neg_sub_neg]
  rw [norm_sub_rev]
  exact r _ hs _ ht

lemma Follows.mono {C D : ℝ} (j : Follows F P i U C) (h : C ≤ D) :
    Follows F P i U D := fun s hs t ht => (j s hs t ht).trans h

lemma follows {cal : Calibration F.base} (d : Input cal f β C₇ s H G) (ss : f.ss ≤ 1)
    (side : Side e i j) (rec₀ : Recipe T P.N (width P.N) M ε)
    (paid : Repeat.impulse P.N P.t₁ (Repeat.radius e) + bill cal C₇ G P.N f.Q ≤ M)
    (d₀ : 2*G+(bill cal C₇ G P.N f.Q+ε) ≤ D) (dp : 0 ≤ D) :
    ∃ o, Follows F P i (orient o (rec₀.force (rec₀.idx
      (s,history P s e.left-history P s e.right)))) (growth F.base * D) := by
  obtain ⟨Y,l⟩ := CoreEstimate.extract d.actual d.signal_le d.gp.le
  obtain ⟨K,m⟩ := d.motion l
  have he : KeplerVolume.state K s = history P s e.left-history P s e.right :=
    Prod.ext m.anchor m.speed
  have a := rec₀.follows K m.total m.count s
    ⟨d.date.1,d.date.2.trans d.actual.stop⟩ P.t₁ ⟨d.actual.ph.nn,d.actual.stop⟩
    (affordable d l m ss paid)
  rw [he] at a
  let U := rec₀.force (rec₀.idx (s,history P s e.left-history P s e.right))
  have p := (SignedFlight.pair_cont d.actual e.left e.right).integrableOn_compact
    (μ:=volume) isCompact_Icc
  have q := (strike_int m.total P.N s (width P.N)).mono_set
    (Icc_subset_Icc_right d.actual.stop)
  have r := U.int.mono_set (Icc_subset_Icc_right d.actual.stop)
  have h := two (U:=U) d.actual d.signal_le side fun x hx y hy =>
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add ((difference p q hx hy).trans (total d l m ss)) ((difference q r hx hy).trans a))
  obtain ⟨o,y⟩ := h
  exact ⟨o,follow d.actual dp (fun s hs t ht => (y s hs t ht).trans d₀)⟩

end
end CoulombR12.CoreForce
