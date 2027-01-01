import CoulombR12.TwoPrefixes.Width
import CoulombR12.TwoPrefixes.Third

/-! Lemma l:mixedpulse for two samples, two strong graphs and separate stopping horizons. Only the first pair needs isolation for the first two bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TwoPrefixes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages PulseDetails CoulombR3.Section2.Repeat
variable {n k : ℕ} {P : GroupSystem n} {Q : GroupSystem k}
  {e : LocalEdge P} {f : LocalEdge Q}
  {F : Profile P e.left e.right} {G : Profile Q f.left f.right}
  {B : VlasovBackground} {T Tbar A₀ K L Θ R ℓ H M A β W γ ε s t b d : ℝ}
  {J : Set ℝ} {a : Constants T}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

structure Bounds {Q : GroupSystem n} (B : VlasovBackground) (β : ℝ) (a : Constants B.T)
    (e : LocalEdge P) (f : LocalEdge Q) (F : Profile P e.left e.right) : Prop where
  pulse : Pulse a F
  width : ∀ A₀ : ℝ, 0 < A₀ → ∀ K : ℝ, 0 ≤ K → ∀ J : Set ℝ, J ⊆ Icc 0 P.t₁ →
    J ⊆ Icc 0 Q.t₁ → Main a F J →
    let x := P.totalWeight e.left e.right B.T A₀
    let y := Q.totalWeight f.left f.right B.T A₀
    (∫ t in J, (1+|t-F.tau|/F.h)*secantKernel K P.N (Repeat.radius e t) (Repeat.radius f t)) ≤
      widthPrice B β a K*A₀*(Real.log P.N)^2*Real.sqrt (x*y)
  one : ∀ K : ℝ, 0 ≤ K → ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc 0 P.t₁ →
    J ⊆ Icc 0 Q.t₁ → Main a F J →
    (∫ t in J, |t-F.tau| * secantKernel K P.N (Repeat.radius e t) (Repeat.radius f t)) ≤
      K/a.c * (Real.sqrt (massI e*massI f)+massI f)/F.Q
  two : ∀ G : Profile Q f.left f.right, Pulse a G →
    ∀ K : ℝ, 0 ≤ K → ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc 0 P.t₁ →
    J ⊆ Icc 0 Q.t₁ → Main a F J → Main a G J →
    let m := ⨅ u : ℝ, ∫ t in J, |t-u| * secantKernel K P.N (Repeat.radius e t) (Repeat.radius f t)
    let θ := min (pulseTheta P.N F.p F.Q) (pulseTheta Q.N G.p G.Q)
    m ≤ 2*(K/a.c)*ceiling a^2*θ^(1/3:ℝ) ∧ m ≤ 2*(K/a.c)*ceiling a^(2:ℝ)*θ^(1/4:ℝ)

theorem lemma_mixedpulse (B : VlasovBackground) (β : ℝ) :
    ∃ (ε : ℝ) (a : Constants B.T), 0 < ε ∧ a.lag = cell B.T B.L0 ∧
    ∀ {n : ℕ} {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω']
      {S : CharacteristicSample B n Ω} {S' : CharacteristicSample B n Ω'}
      {ω : Ω} {ω' : Ω'} {s t : ℝ} {P Q : GroupSystem n}, 3 ≤ n →
    IsPhysicalSystem B S ω s P → IsPhysicalSystem B S' ω' t Q →
    ∀ U V : SimpleGraph (Fin n),
    (∀ W, IsUnionOfOneOrTwoStrongComponents U W → FormsBulkTestGroupOn B P s (bulkKStar β) W) →
    (∀ W, IsUnionOfOneOrTwoStrongComponents V W → FormsBulkTestGroupOn B Q t (bulkKStar β) W) →
    ∀ (e : LocalEdge P) (f : LocalEdge Q), Individual.Isolated B e ε →
      ∃ F : Profile P e.left e.right, Bounds B β a e f F ∧
        (Individual.Isolated B f ε → ∃ G : Profile Q f.left f.right, Pulse a G) := by
  obtain ⟨ε,a,ep,l,pairs⟩ := lemma_pulse.{u} B β
  refine ⟨ε,a,ep,l,?_⟩
  intro n Ω Ω' _ _ S S' ω ω' s t P Q hn p q U V xs ys e f iso
  obtain ⟨F,h⟩ := pairs hn p U xs e iso
  have eq : Q.N = P.N := q.2.2.2.2.1.trans p.2.2.2.2.1.symm
  refine ⟨F,⟨h,?_,?_,?_⟩,pairs hn q V ys f⟩
  · exact fun _ ap _ kp _ i j w => width q ys hn ap kp h eq i j w
  · exact fun _ kp _ me i j w => one h eq q.2.2.1 kp me i j w
  · exact fun _ g _ kp _ me i j w w' =>
      ⟨third h g eq kp me i j w w',two h g eq kp me i j w w'⟩

end
end CoulombR12.TwoPrefixes
