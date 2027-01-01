import CoulombR12.Fan.Scales

/-! Spanning forest argument from ATG at the R12 powers. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000

instance : NeZero m₀ := ⟨Nat.ne_of_gt one_le_m₀⟩



set_option maxHeartbeats 4000000 in
/-- `m₀` internally disjoint present walks between the same endpoints, each with one
strong edge at an internal vertex, contradict the extended tree bound. -/
theorem exceptional_false
    {N : ℕ} (w : Fin N → Fin N → ℝ) (hw : ∀ i j, w i j = w j i)
    (hN : 1 < (N : ℝ))
    (walks : Fin m₀ → FanWalk N)
    (hsame0 : ∀ k, (walks k).vert 0 = (walks 0).vert 0)
    (hsame1 : ∀ k, (walks k).vert (Fin.last (walks k).nEdge) =
      (walks 0).vert (Fin.last (walks 0).nEdge))
    (hdisj : ∀ k₁ k₂ : Fin m₀, k₁ ≠ k₂ →
      ∀ i : Fin ((walks k₁).nEdge + 1), (walks k₁).IsInternal i →
        ∀ j : Fin ((walks k₂).nEdge + 1), (walks k₂).IsInternal j →
          (walks k₁).vert i ≠ (walks k₂).vert j)
    (hpres : ∀ k : Fin m₀, ∀ i : Fin (walks k).nEdge,
      (N : ℝ) ^ (-α₀) ≤ w ((walks k).vert i.castSucc) ((walks k).vert i.succ))
    (hexc : ∀ k : Fin m₀, ∃ i : Fin ((walks k).nEdge + 1), (walks k).IsInternal i ∧
      ∃ u : Fin N, u ≠ (walks k).vert i ∧ (N : ℝ) ^ β₀ < w ((walks k).vert i) u)
    (htree : ExtendedTree w hw ((N : ℝ) ^ (2 : ℝ))) : False := by
  have hexcSpec : ∀ k, (walks k).IsInternal (Classical.choose (hexc k)) ∧
      ∃ u : Fin N, u ≠ (walks k).vert (Classical.choose (hexc k)) ∧
        (N : ℝ) ^ β₀ < w ((walks k).vert (Classical.choose (hexc k))) u :=
    fun k => Classical.choose_spec (hexc k)
  let excVert : Fin m₀ → Fin N := fun k => (walks k).vert (Classical.choose (hexc k))
  let excNbr : Fin m₀ → Fin N := fun k => Classical.choose (hexcSpec k).2
  have hexcNbr : ∀ k, excNbr k ≠ excVert k ∧
      (N : ℝ) ^ β₀ < w (excVert k) (excNbr k) := by
    intro k
    simpa [excNbr, excVert] using Classical.choose_spec (hexcSpec k).2
  have hexcInj : Function.Injective excVert := by
    intro k₁ k₂ h
    by_contra hne
    exact hdisj k₁ k₂ hne _ (hexcSpec k₁).1 _ (hexcSpec k₂).1 h
  let ends : Finset (Fin N) :=
    insert ((walks 0).vert 0) {(walks 0).vert (Fin.last (walks 0).nEdge)}
  let internals : Finset (Fin N) :=
    (fanIdx m₀).biUnion fun k : Fin m₀ => (walks k).internalIdx.image (walks k).vert
  let extras : Finset (Fin N) := (fanIdx m₀).image excNbr
  let V : Finset (Fin N) := ends ∪ internals ∪ extras
  have hends : ends.card ≤ 2 := by
    have hle := Finset.card_insert_le ((walks 0).vert 0)
      ({(walks 0).vert (Fin.last (walks 0).nEdge)} : Finset (Fin N))
    have hs : Finset.card {(walks 0).vert (Fin.last (walks 0).nEdge)} = 1 :=
      Finset.card_singleton _
    have : ends.card ≤ 1 + 1 := by simpa [ends, hs] using hle
    omega
  have hint_one : ∀ k : Fin m₀,
      ((walks k).internalIdx.image (walks k).vert).card ≤ 299 := by
    intro k
    exact (Finset.card_image_le).trans (walks k).internalIdx_card
  have hint : internals.card ≤ 299 * m₀ := by
    have h1 : internals.card ≤
        ∑ k : Fin m₀, ((walks k).internalIdx.image (walks k).vert).card := by
      have hle := Finset.card_biUnion_le
        (s := fanIdx m₀)
        (t := fun k => (walks k).internalIdx.image (walks k).vert)
      simpa [internals, fanIdx_eq_univ] using hle
    have h2 : ∑ k : Fin m₀, ((walks k).internalIdx.image (walks k).vert).card ≤
        ∑ _k : Fin m₀, 299 := Finset.sum_le_sum fun k _ => hint_one k
    have h3 : ∑ _k : Fin m₀, (299 : ℕ) = 299 * m₀ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm]
    exact h1.trans (h2.trans_eq h3)
  have hextras : extras.card ≤ m₀ := by
    have hle := Finset.card_image_le (s := fanIdx m₀) (f := excNbr)
    have hcard : (fanIdx m₀).card = m₀ := fanIdx_card m₀
    have : extras.card ≤ (fanIdx m₀).card := by
      simpa [extras] using hle
    rwa [hcard] at this
  have hVcard : V.card ≤ 300 * m₀ + 2 := by
    have h12 : (ends ∪ internals).card ≤ ends.card + internals.card :=
      Finset.card_union_le ends internals
    have h123 : V.card ≤ (ends ∪ internals).card + extras.card := by
      simpa [V] using Finset.card_union_le (ends ∪ internals) extras
    have hsum : (299 : ℕ) * m₀ + m₀ = 300 * m₀ := by
      calc (299 : ℕ) * m₀ + m₀ = 299 * m₀ + 1 * m₀ := by rw [Nat.one_mul]
        _ = (299 + 1) * m₀ := by rw [← Nat.add_mul]
        _ = 300 * m₀ := by norm_num
    calc V.card
        ≤ (ends ∪ internals).card + extras.card := h123
      _ ≤ ends.card + internals.card + extras.card := Nat.add_le_add_right h12 _
      _ ≤ 2 + 299 * m₀ + m₀ :=
          Nat.add_le_add (Nat.add_le_add hends hint) hextras
      _ = 300 * m₀ + 2 := by
          rw [Nat.add_assoc, hsum, Nat.add_comm]
  let a0 : Fin N := (walks 0).vert 0
  let a1 : Fin N := (walks 0).vert (Fin.last (walks 0).nEdge)
  have hstart_ends : a0 ∈ ends := by
    unfold ends
    exact Finset.mem_insert_self a0 ({a1} : Finset (Fin N))
  have hstart_mem : a0 ∈ V :=
    Finset.mem_union_left extras (Finset.mem_union_left internals hstart_ends)
  have hlast_ends : a1 ∈ ends := by
    unfold ends
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a1)
  have hlast_mem : a1 ∈ V :=
    Finset.mem_union_left extras (Finset.mem_union_left internals hlast_ends)
  have hpath_mem : ∀ k (i : Fin ((walks k).nEdge + 1)), (walks k).vert i ∈ V := by
    intro k i
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      rw [hi, hsame0 k]
      exact hstart_mem
    · by_cases hiN : i.val = (walks k).nEdge
      · have hi : i = Fin.last (walks k).nEdge := Fin.ext (by
          rw [Fin.val_last]
          exact hiN)
        rw [hi, hsame1 k]
        exact hlast_mem
      · have hiLt := i.isLt
        have hinti : (walks k).IsInternal i := by
          refine ⟨?_, ?_⟩ <;> omega
        have hmemi : i ∈ (walks k).internalIdx := by
          rw [FanWalk.internalIdx]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinti⟩
        have himg : (walks k).vert i ∈ (walks k).internalIdx.image (walks k).vert :=
          Finset.mem_image.mpr ⟨i, hmemi, rfl⟩
        have hint_mem : (walks k).vert i ∈ internals :=
          Finset.mem_biUnion.mpr ⟨k, fanIdx_mem m₀ k, himg⟩
        exact Finset.mem_union_left extras (Finset.mem_union_right ends hint_mem)
  have hextra_mem : ∀ k, excNbr k ∈ V := fun k =>
    Finset.mem_union_right (ends ∪ internals)
      (Finset.mem_image.mpr ⟨k, fanIdx_mem m₀ k, rfl⟩)
  let Vtx := {x : Fin N // x ∈ V}
  let vAt (k : Fin m₀) (i : Fin ((walks k).nEdge + 1)) : Vtx :=
    ⟨(walks k).vert i, hpath_mem k i⟩
  let idxLe (k : Fin m₀) (j : ℕ) (hj : j ≤ (walks k).nEdge) :
      Fin ((walks k).nEdge + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let pathEdge : Fin N → Fin N → Prop := fun x y =>
    ∃ k : Fin m₀, ∃ i : Fin (walks k).nEdge,
      s(x, y) = s((walks k).vert i.castSucc, (walks k).vert i.succ)
  let strongEdge : Fin N → Fin N → Prop := fun x y =>
    ∃ k : Fin m₀, s(x, y) = s(excVert k, excNbr k)
  let G : SimpleGraph Vtx := {
    Adj := fun a b => a ≠ b ∧ (pathEdge a.1 b.1 ∨ strongEdge a.1 b.1)
    symm := by
      constructor
      intro a b h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with hpath | hstrong
      · rcases hpath with ⟨k, i, he⟩
        exact Or.inl ⟨k, i, (Sym2.eq_swap (a := b.1) (b := a.1)).trans he⟩
      · rcases hstrong with ⟨k, he⟩
        exact Or.inr ⟨k, (Sym2.eq_swap (a := b.1) (b := a.1)).trans he⟩
    loopless := by
      constructor
      intro a h
      exact h.1 rfl }
  let H : SimpleGraph Vtx := {
    Adj := fun a b => a ≠ b ∧ strongEdge a.1 b.1
    symm := by
      constructor
      intro a b h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with ⟨k, he⟩
      exact ⟨k, (Sym2.eq_swap (a := b.1) (b := a.1)).trans he⟩
    loopless := by
      constructor
      intro a h
      exact h.1 rfl }
  have hpathAdj : ∀ k (i : Fin (walks k).nEdge),
      G.Adj (vAt k i.castSucc) (vAt k i.succ) := by
    intro k i
    refine ⟨?_, Or.inl ⟨k, i, rfl⟩⟩
    intro heq
    exact (walks k).hcons i (congrArg Subtype.val heq)
  have hstrongAdj : ∀ k, G.Adj (vAt k (Classical.choose (hexc k)))
      ⟨excNbr k, hextra_mem k⟩ := by
    intro k
    refine ⟨?_, Or.inr ⟨k, rfl⟩⟩
    intro heq
    exact (hexcNbr k).1 (congrArg Subtype.val heq).symm
  have hreach_step : ∀ (k : Fin m₀) (j : ℕ) (hj : j ≤ (walks k).nEdge),
      G.Reachable (vAt k 0) (vAt k (idxLe k j hj)) := by
    intro k j
    induction j with
    | zero =>
      intro hj
      simp [show idxLe k 0 hj = 0 from Fin.ext rfl]
    | succ j ih =>
      intro hj
      have hj' : j ≤ (walks k).nEdge := Nat.le_of_succ_le hj
      have hjlt : j < (walks k).nEdge := Nat.lt_of_succ_le hj
      let i : Fin (walks k).nEdge := ⟨j, hjlt⟩
      have hadj := hpathAdj k i
      have hsrc : i.castSucc = idxLe k j hj' := Fin.ext rfl
      have hdst : i.succ = idxLe k (j + 1) hj := Fin.ext rfl
      rw [hsrc, hdst] at hadj
      exact (ih hj').trans (SimpleGraph.Adj.reachable hadj)
  let root : Vtx := vAt 0 0
  have hfrom₀ : ∀ k, vAt k 0 = root := by
    intro k
    apply Subtype.ext
    simpa [vAt, root] using hsame0 k
  have hreach_all : ∀ a : Vtx, G.Reachable root a := by
    intro a
    rcases Finset.mem_union.mp a.2 with hleft | hex
    · rcases Finset.mem_union.mp hleft with hend | hintm
      · simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hend
        rcases hend with hstart | hlast
        · have ha : a = root := Subtype.ext (by simpa [root, vAt] using hstart)
          simp [ha]
        · have hreach := hreach_step 0 (walks 0).nEdge le_rfl
          rw [hfrom₀ 0] at hreach
          have hfin : Fin.last (walks 0).nEdge = idxLe 0 (walks 0).nEdge le_rfl :=
            Fin.ext (by simp [idxLe, Fin.val_last])
          have ha : a = vAt 0 (idxLe 0 (walks 0).nEdge le_rfl) := by
            apply Subtype.ext
            simpa [vAt, hfin] using hlast
          simpa [ha] using hreach
      · simp only [internals, Finset.mem_biUnion, Finset.mem_image] at hintm
        rcases hintm with ⟨k, _hk, i, hi, hi_eq⟩
        have hi' : (walks k).IsInternal i := by
          simpa [FanWalk.internalIdx, FanWalk.IsInternal] using hi
        have hle : i.val ≤ (walks k).nEdge := by
          have := hi'.2
          have := i.isLt
          omega
        have hreach := hreach_step k i.val hle
        rw [hfrom₀ k] at hreach
        have hidx : i = idxLe k i.val hle := Fin.ext rfl
        have ha : a = vAt k i := Subtype.ext hi_eq.symm
        rw [← hidx] at hreach
        simpa [ha] using hreach
    · simp only [extras, Finset.mem_image] at hex
      rcases hex with ⟨k, _, hk⟩
      have hi := (hexcSpec k).1
      have hle : (Classical.choose (hexc k)).val ≤ (walks k).nEdge := by
        have := hi.2
        have := (Classical.choose (hexc k)).isLt
        omega
      have hreach := hreach_step k (Classical.choose (hexc k)).val hle
      rw [hfrom₀ k] at hreach
      have hidx : idxLe k (Classical.choose (hexc k)).val hle =
          Classical.choose (hexc k) := Fin.ext rfl
      rw [hidx] at hreach
      have hadj := hstrongAdj k
      have htrans := hreach.trans (SimpleGraph.Adj.reachable hadj)
      have ha : a = ⟨excNbr k, hextra_mem k⟩ := Subtype.ext hk.symm
      simpa [ha] using htrans
  have hconn : G.Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨root, hreach_all⟩
  have hHG : H ≤ G := by
    intro a b hab
    exact ⟨hab.1, Or.inr hab.2⟩
  obtain ⟨F, hFH, hFacy, hFreach⟩ := H.exists_isAcyclic_reachable_eq_le
  obtain ⟨T, hFT, hTG, hTtree⟩ :=
    hconn.exists_isTree_le_of_le_of_isAcyclic (le_trans hFH hHG) hFacy
  let excI : Fin m₀ → Vtx := fun k => vAt k (Classical.choose (hexc k))
  have hinjI : Function.Injective excI := by
    intro k₁ k₂ h
    apply hexcInj
    simpa [excI, vAt, excVert] using congrArg Subtype.val h
  have hdeg : ∀ k, 0 < F.degree (excI k) := by
    intro k
    let a := excI k
    let b : Vtx := ⟨excNbr k, hextra_mem k⟩
    have hHadj : H.Adj a b := by
      refine ⟨?_, ⟨k, rfl⟩⟩
      intro heq
      exact (hexcNbr k).1 (congrArg Subtype.val heq).symm
    have hreach : F.Reachable a b := by
      rw [hFreach]
      exact SimpleGraph.Adj.reachable hHadj
    obtain ⟨p⟩ := hreach
    have hne : a ≠ b := hHadj.1
    have hlen : 0 < p.length := by
      by_contra h0
      have hzero : p.length = 0 := Nat.eq_zero_of_not_pos h0
      have hab : a = b := by
        have hL : p.getVert p.length = b := p.getVert_length
        have hZ : p.getVert 0 = a := p.getVert_zero
        have hEq : p.getVert 0 = p.getVert p.length := by simp [hzero]
        exact hZ.symm.trans (hEq.trans hL)
      exact hne hab
    have hadj := p.adj_getVert_succ (by omega : 0 < p.length)
    rw [p.getVert_zero] at hadj
    exact (SimpleGraph.degree_pos_iff_exists_adj F a).2 ⟨p.getVert 1, hadj⟩
  have hSDeg : m₀ ≤ 2 * F.edgeFinset.card := by
    let s : Finset Vtx := (fanIdx m₀).image excI
    have hcard : s.card = m₀ := by
      rw [Finset.card_image_of_injective _ hinjI, fanIdx_card]
    have hpoint : ∀ v, v ∈ s → 1 ≤ F.degree v := by
      intro v hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact Nat.succ_le_of_lt (hdeg k)
    have hsum : m₀ ≤ ∑ v ∈ s, F.degree v := by
      have h1 : ∑ v ∈ s, (1 : ℕ) = s.card := by simp
      have hle := Finset.sum_le_sum fun v hv => hpoint v hv
      simpa [h1, hcard] using hle
    have hle_all : ∑ v ∈ s, F.degree v ≤ ∑ v, F.degree v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun _ _ _ => Nat.zero_le _)
    have hhand : ∑ v, F.degree v = 2 * F.edgeFinset.card :=
      F.sum_degrees_eq_twice_card_edges
    omega
  let m := Fintype.card Vtx
  have hm_eq : m = V.card := by
    simpa only [m, Vtx] using (Fintype.card_coe V)
  have hm_le : m ≤ 302 * m₀ + 1 := by
    have hm₀ : 1 ≤ m₀ := one_le_m₀
    omega
  let ε : Fin m ≃ Vtx := (Fintype.equivFin Vtx).symm
  let φ : Fin m → Fin N := fun i => (ε i).1
  have hφ : Function.Injective φ := by
    intro i j h
    exact ε.injective (Subtype.ext h)
  let T' : SimpleGraph (Fin m) := T.comap ε
  let F' : SimpleGraph (Fin m) := F.comap ε
  have htree' : T'.IsTree :=
    (SimpleGraph.Iso.isTree_iff (SimpleGraph.Iso.comap ε T)).2 hTtree
  have hFT' : F' ≤ T' := by
    intro i j hij
    simpa [F', T', SimpleGraph.comap_adj] using hFT
      (by simpa [F', SimpleGraph.comap_adj] using hij)
  have hcardF : F'.edgeFinset.card = F.edgeFinset.card :=
    (SimpleGraph.Iso.comap ε F).card_edgeFinset_eq
  have hSDeg' : m₀ ≤ 2 * F'.edgeFinset.card := by
    rw [hcardF]
    exact hSDeg
  have hDcard : T'.edgeFinset.card ≤ 301 * m₀ := by
    have hcard : T'.edgeFinset.card + 1 = Fintype.card (Fin m) := htree'.card_edgeFinset
    have hfin : Fintype.card (Fin m) = m := by simp
    have hle : T'.edgeFinset.card + 1 ≤ 300 * m₀ + 2 := by
      rw [hcard, hfin, hm_eq]
      exact hVcard
    have hm₀ : 1 ≤ m₀ := one_le_m₀
    omega
  let wE : Sym2 (Fin m) → ℝ :=
    Sym2.lift ⟨fun i j => w (φ i) (φ j), fun i j => hw (φ i) (φ j)⟩
  have hstrong_w : ∀ e, e ∈ F'.edgeFinset → (N : ℝ) ^ β₀ ≤ wE e := by
    intro e he
    induction e using Sym2.ind with
    | mk i j =>
      have hadj : F'.Adj i j := by
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      have hFadj : F.Adj (ε i) (ε j) := by
        simpa [F', SimpleGraph.comap_adj] using hadj
      have hHadj : H.Adj (ε i) (ε j) := hFH hFadj
      rcases hHadj.2 with ⟨k, heq⟩
      have hge : (N : ℝ) ^ β₀ ≤ w (ε i).1 (ε j).1 := by
        have hlt := (hexcNbr k).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]
          exact le_of_lt hlt
        · rw [hx, hy, hw]
          exact le_of_lt hlt
      simpa [wE, φ, Sym2.lift_mk] using hge
  have hpresent_w : ∀ e, e ∈ T'.edgeFinset → (N : ℝ) ^ (-α₀) ≤ wE e := by
    intro e he
    induction e using Sym2.ind with
    | mk i j =>
      have hadj : T'.Adj i j := by
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      have hTadj : T.Adj (ε i) (ε j) := by
        simpa [T', SimpleGraph.comap_adj] using hadj
      have hGadj : G.Adj (ε i) (ε j) := hTG hTadj
      have hge : (N : ℝ) ^ (-α₀) ≤ w (ε i).1 (ε j).1 := by
        rcases hGadj.2 with ⟨k, i0, heq⟩ | ⟨k, heq⟩
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hx, hy]
            exact hpres k i0
          · rw [hx, hy, hw]
            exact hpres k i0
        · rw [Sym2.eq_iff] at heq
          have hcomp : (N : ℝ) ^ (-α₀) ≤ (N : ℝ) ^ β₀ :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hN)
              (by linarith [α₀_pos, β₀_pos])
          have hpair : (N : ℝ) ^ β₀ ≤ w (ε i).1 (ε j).1 := by
            rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [hx, hy]
              exact le_of_lt (hexcNbr k).2
            · rw [hx, hy, hw]
              exact le_of_lt (hexcNbr k).2
          exact hcomp.trans hpair
      simpa [wE, φ, Sym2.lift_mk] using hge
  have hprod : ∏ e ∈ T'.edgeFinset, wE e ≤ (N : ℝ) ^ (2 : ℝ) := by
    have happ := htree m hm_le T' φ hφ htree'
    unfold weightTreeProduct at happ
    unfold wE
    exact happ
  have hSD : F'.edgeFinset ⊆ T'.edgeFinset := SimpleGraph.edgeFinset_mono hFT'
  exact tree_false (N : ℝ) hN T'.edgeFinset F'.edgeFinset wE
    hSD hSDeg' hDcard hstrong_w hpresent_w hprod

/-- At most `m₀ - 1` internally disjoint present walks between one pair of endpoints can
each contain an exceptional internal vertex. -/
theorem exceptional_le
    {N m : ℕ} (hmpos : 0 < m) (w : Fin N → Fin N → ℝ) (hw : ∀ i j, w i j = w j i)
    (hN : 1 < (N : ℝ))
    (walks : Fin m → FanWalk N)
    (hsame0 : ∀ k, (walks k).vert 0 = (walks ⟨0, hmpos⟩).vert 0)
    (hsame1 : ∀ k, (walks k).vert (Fin.last (walks k).nEdge) =
      (walks ⟨0, hmpos⟩).vert (Fin.last (walks ⟨0, hmpos⟩).nEdge))
    (hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      ∀ i : Fin ((walks k₁).nEdge + 1), (walks k₁).IsInternal i →
        ∀ j : Fin ((walks k₂).nEdge + 1), (walks k₂).IsInternal j →
          (walks k₁).vert i ≠ (walks k₂).vert j)
    (hpres : ∀ k : Fin m, ∀ i : Fin (walks k).nEdge,
      (N : ℝ) ^ (-α₀) ≤ w ((walks k).vert i.castSucc) ((walks k).vert i.succ))
    (hexc : ∀ k : Fin m, ∃ i : Fin ((walks k).nEdge + 1), (walks k).IsInternal i ∧
      ∃ u : Fin N, u ≠ (walks k).vert i ∧ (N : ℝ) ^ β₀ < w ((walks k).vert i) u)
    (htree : ExtendedTree w hw ((N : ℝ) ^ (2 : ℝ))) : m ≤ m₀ - 1 := by
  by_contra hgt
  have hm : m₀ ≤ m := by
    have hm₀ : 1 ≤ m₀ := one_le_m₀
    omega
  let emb : Fin m₀ → Fin m := fun k => ⟨k.1, by
    have hk := k.isLt
    omega⟩
  have hem₀ : emb 0 = ⟨0, hmpos⟩ := Fin.ext (by simp [emb])
  let walks' : Fin m₀ → FanWalk N := fun k => walks (emb k)
  refine exceptional_false w hw hN walks' ?_ ?_ ?_ ?_ ?_ htree
  · intro k
    show (walks (emb k)).vert 0 = (walks (emb 0)).vert 0
    rw [hem₀]
    exact hsame0 (emb k)
  · intro k
    show (walks (emb k)).vert (Fin.last (walks (emb k)).nEdge) =
      (walks (emb 0)).vert (Fin.last (walks (emb 0)).nEdge)
    rw [hem₀]
    exact hsame1 (emb k)
  · intro k₁ k₂ hne i hi j hj
    exact hdisj (emb k₁) (emb k₂) (by
      intro h
      apply hne
      exact Fin.ext (by simpa [emb] using congrArg Fin.val h)) i hi j hj
  · intro k i
    simpa [walks'] using hpres (emb k) i
  · intro k
    simpa [walks'] using hexc (emb k)
end
end CoulombR12.Fan
