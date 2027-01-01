import CoulombR12.Mixed.Ready

/-! Transfer between stopped histories, before specializing the
visit witness to the independent characteristics. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
variable {ψ H A D x y : ℝ} {p₀ : LocalTestParams}
variable {ℓ Q' : ℝ} {touch other : ℝ → Prop} {flag sign : Prop}
    {F : History N s c C r} {G : History N u c C q}

def Answer (p : LocalTestParams) (N K c C m : ℝ) (f g : Prop) :=
  m ≤ absolute K c C ∧ (¬(f ∧ g) → m ≤ gain p N)

namespace Ready
variable (R : Ready p₀ A H ψ c C K N)
include R

theorem finish (h : x ≤ gain p₀ N) : Answer p₀ N K c C x flag sign :=
  ⟨h.trans (R.cap.trans R.absolute_one),fun _ => h⟩

theorem unrelated (l : v ≤ s) (m : v ≤ u) (v₀ : 0 ≤ v)
    (a : Classified p₀ N s c C ψ Q ℓ r touch flag)
    (d : Classified p₀ N u c C ψ Q' ℓ q other sign)
    (x : Light p₀ N s r) (y : Light p₀ N u q) :
    Repeat.cost K N v r q ≤ gain p₀ N := by
  rcases a with ⟨F,f,_⟩|f
  · exact R.light_case l m f y
  rcases d with ⟨G,g,_⟩|g
  · exact Repeat.symm.le.trans (R.light_case m l g x)
  exact R.diffuse l m v₀ f g

theorem neighbours (l : v ≤ s) (m : v ≤ u) (f : Stopped F ψ Q ℓ touch)
    (g : Stopped G ψ Q ℓ touch) (a : N^(-p₀.chi) ≤ F.θ → flag)
    (d : N^(-p₀.chi) ≤ G.θ → sign) (gap : |F.τ-G.τ| ≤ 2*F.lag) :
    Answer p₀ N K c C (Repeat.cost K N v r q) flag sign := by
  have t := R.toScale
  have e := F.nearby G t.pos R.hk R.hc t.big l m (f.lag.trans g.lag.symm) gap
    (t.secondary f.tail).1 (t.secondary g.tail).1
  let U := 2*(K/c)*C^(2:ℝ)
  have k : 0 ≤ U := by unfold U; positivity [R.hk,R.hc,t.cp]
  have bound {x : ℝ} (p : min F.θ G.θ ≤ x) :
      Repeat.cost K N v r q ≤ U*x^(1/4:ℝ)+4*K*z p₀ N :=
    e.trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_min F.nonneg G.nonneg) p (by norm_num)) k) le_rfl)
  have charge := R.close
  change (U+4*K)*z p₀ N ≤ _ at charge
  rw [add_mul] at charge
  constructor
  · have low := (le_add_of_nonneg_left (mul_nonneg k t.zp.le)).trans (charge.trans R.cap)
    refine (bound ((min_le_left ..).trans F.cap)).trans ?_
    rw [absolute,add_comm (1:ℝ)]
    exact add_le_add le_rfl low
  · intro h
    have o : min F.θ G.θ ≤ N ^ (-p₀.chi) := by
      by_contra n
      have b := le_min_iff.mp (le_of_not_ge n)
      exact h ⟨a b.1,d b.2⟩
    have j := bound o
    rw [← Real.rpow_mul t.pos.le,show -p₀.chi * (1/4:ℝ) = -p₀.chi/4 by ring] at j
    exact j.trans charge

theorem shared (l : v ≤ s) (m : v ≤ u) (v₀ : 0 ≤ v)
    (a : Classified p₀ N s c C ψ Q ℓ r touch flag)
    (d : Classified p₀ N u c C ψ Q ℓ q touch sign)
    (unmarked : ∀ t t', touch t → touch t' → |t-t'| ≤ 2*ℓ) :
    Answer p₀ N K c C (Repeat.cost K N v r q) flag sign := by
  rcases a with ⟨F,f,o⟩|f <;> rcases d with ⟨G,g,j⟩|g
  · rcases le_or_gt |F.τ-G.τ| (2*F.lag) with gap|gap
    · exact R.neighbours l m f g o j gap
    rcases f.cross_or_visit g R.toScale with p|⟨a,b⟩
    · have t := R.toScale
      exact R.finish ((F.either_side G t.pos R.hk R.hc t.big l m
        (f.speed.trans g.speed.symm) (f.lag.trans g.lag.symm) gap t.zp t.zu
        (t.small_tail F.speed f.floor F.dn f.tail)
        (t.small_tail G.speed g.floor G.dn g.tail) p).trans R.far)
    · exact (gap.not_ge ((unmarked _ _ a b).trans_eq (by rw [f.lag]))).elim
  · exact R.finish (R.weak l m f g)
  · exact R.finish (Repeat.symm.le.trans (R.weak m l g f))
  · exact R.finish (R.diffuse l m v₀ f g)

end Ready
end Passages.Mixed
end
end CoulombR12
