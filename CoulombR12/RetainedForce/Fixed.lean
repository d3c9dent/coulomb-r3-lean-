import CoulombR12.RetainedForce.Phase

/-! The physical history supplies a signed measurement. No absolute orbit or unobserved endpoint enters the Borel force rule. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
open JumpArc (slope slope_pos Center)
open CoreEstimate (Match Motion ActualPair inner mulK discrepancy coeff perturb)
open SignedFlight (impulseError)
open Prescribed (spent distance)
variable {n : ℕ} {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P}
    {F : FlowData a T} {B : VlasovBackground} {C₇ : ℝ}
    {f : Profile P e.left e.right} {cal : Calibration B}
attribute [local irreducible] Density.move Returns.Force.go

open Returns (Force)
open CoreForce (orient Follows)
open Prescribed (Point)

/-- Read an actual signed pin, undoing the spatial shear before the force is chosen. -/
def read (z : RoughPin) : Point := (max z.1 0,(TreeVolume.pre z).2)

lemma read_meas : Measurable read :=
  (measurable_fst.max measurable_const).prodMk TreeVolume.pre_cont.snd.measurable

def record (P : GroupSystem n) (e : LocalEdge P) (t : ℝ) : RoughPin :=
  (t,Restoration.castPin t (history P (max t 0) e.left-history P (max t 0) e.right))

lemma read_eq (P : GroupSystem n) (e : LocalEdge P) (t : ℝ) :
    read (record P e t) = (max t 0,history P (max t 0) e.left-history P (max t 0) e.right) := by
  rw [read,record,TreeVolume.pre_cast]

/-- The Borel function is chosen before the physical system, the edge, the time and the profile.
    G bounds the external signal only, excluding the natural radius. -/
theorem fixed (F : FlowData a T) (N c p q : ℝ) :
    ∃ A : RoughPin × ℝ → R3, Measurable A ∧
    ∀ {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {t C₇ G : ℝ}
      {cal : Calibration F.base} {f : Profile P e.left e.right},
      P.N = N → Match cal f → Actual F.base P → max t 0 ∈ Icc 0 P.t₁ →
      P.r e.left e.right (max t 0) ≤ C₇*f.p → 1 ≤ f.Dscale →
      width P.N f.Q ≤ min 1 (f.lag/2) → 0 ≤ G → signal F.base e P.t₁ ≤ G →
      inner cal C₇ * (G + radius P.N f.Q) < slope cal.c C₇ * f.Q / 2 →
      Bin f C₇ c p q → f.ss ≤ 1 →
      ∃ U : Force T,
        (∀ u, U.g u = A (record P e t,u)) ∧
        U.cost ≤ 8/c^2 * (f.Q * Real.sqrt (f.Dscale / effective P.N f.Q)) ∧
        Follows F P e.left U (constant F.base cal C₇ c * (G+radius P.N f.Q)) ∧
        Follows F P e.right (orient true U) (constant F.base cal C₇ c * (G+radius P.N f.Q)) := by
  obtain ⟨g,m⟩ := law N T c p q
  refine ⟨fun z => g (read z.1,z.2),
    m.1.comp ((read_meas.comp measurable_fst).prodMk measurable_snd),?_⟩
  intro n P e t C₇ G cal f eq h ph hs y hp short gp sig sm v cap
  have d := data h ph hs y hp short gp sig sm
  have r : Plan P.N T c p q g := by rw [eq];exact m
  obtain ⟨U,u,b,i,j⟩ := pinforce (F:=F) d v cap r
  exact ⟨U,fun t' => by dsimp only;rw [read_eq];exact u t',b,i,j⟩

end
end CoulombR12.RetainedForce
