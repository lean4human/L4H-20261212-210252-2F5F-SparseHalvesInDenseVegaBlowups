import Mathlib
import Target

open SimpleGraph

noncomputable def vegaEdgeCount {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : ℕ :=
  (G.induce (↑S : Set (Fin n))).edgeSet.ncard

lemma vegaEdgeCount_eq_half_filter {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) [DecidableRel G.Adj] :
    2 * vegaEdgeCount G S =
      ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card := by
  classical
  have hprod :
      ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card =
        ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_filter]
  rw [← hprod]
  unfold vegaEdgeCount
  have hfin : ((G.induce (↑S : Set (Fin n))).edgeSet).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let E : Finset (Sym2 (Fin n)) :=
    (hfin.toFinset).image (Sym2.map Subtype.val)
  have hEcard : E.card = hfin.toFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  rw [← hEcard]
  let P : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have hsum :
      ∑ e ∈ E, (P.filter (fun p => s(p.1, p.2) = e)).card = P.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, P, Finset.mem_product, E,
        Finset.mem_image, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨e, _, hmem, _⟩
        exact hmem
      · rintro ⟨⟨hu, hv⟩, hadj⟩
        refine ⟨s(u, v), ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩, ⟨⟨hu, hv⟩, hadj⟩, rfl⟩
        exact hadj
    · intro e1 _ e2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
  rw [← hsum]
  have htwo : ∀ e ∈ E, (P.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    simp only [E, Finset.mem_image, Set.Finite.mem_toFinset] at he
    rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a.1 b.1 := he'
      have hne : a.1 ≠ b.1 := G.ne_of_adj hab
      have hmap : Sym2.map Subtype.val s(a, b) = s(a.1, b.1) := rfl
      rw [hmap]
      have hset :
          P.filter (fun p => s(p.1, p.2) = s(a.1, b.1)) =
            {(a.1, b.1), (b.1, a.1)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, P, Finset.mem_product, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩
          exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨a.2, b.2⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨b.2, a.2⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h
      exact hne (Prod.mk.inj h).1
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

lemma vegaEdgeCount_le_two_bipartite {n : ℕ} (G : SimpleGraph (Fin n))
    (S A1 B1 A2 B2 : Finset (Fin n))
    (hcover : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
      (u ∈ A1 ∧ v ∈ B1) ∨ (u ∈ B1 ∧ v ∈ A1) ∨
      (u ∈ A2 ∧ v ∈ B2) ∨ (u ∈ B2 ∧ v ∈ A2)) :
    vegaEdgeCount G S ≤ A1.card * B1.card + A2.card * B2.card := by
  classical
  have h2 := vegaEdgeCount_eq_half_filter G S
  have hprod :
      ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card =
        ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_filter]
  have hsub :
      (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) ⊆
        (A1 ×ˢ B1) ∪ (B1 ×ˢ A1) ∪ (A2 ×ˢ B2) ∪ (B2 ×ˢ A2) := by
    intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp ⊢
    rcases hcover u hp.1.1 v hp.1.2 hp.2 with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hcard := Finset.card_le_card hsub
  have hu1 : ((A1 ×ˢ B1) ∪ (B1 ×ˢ A1) ∪ (A2 ×ˢ B2) ∪ (B2 ×ˢ A2)).card ≤
      2 * (A1.card * B1.card + A2.card * B2.card) := by
    calc
      ((A1 ×ˢ B1) ∪ (B1 ×ˢ A1) ∪ (A2 ×ˢ B2) ∪ (B2 ×ˢ A2)).card
          ≤ ((A1 ×ˢ B1) ∪ (B1 ×ˢ A1) ∪ (A2 ×ˢ B2)).card + (B2 ×ˢ A2).card :=
            Finset.card_union_le _ _
      _ ≤ ((A1 ×ˢ B1) ∪ (B1 ×ˢ A1)).card + (A2 ×ˢ B2).card + (B2 ×ˢ A2).card := by
            linarith [Finset.card_union_le ((A1 ×ˢ B1) ∪ (B1 ×ˢ A1)) (A2 ×ˢ B2)]
      _ ≤ (A1 ×ˢ B1).card + (B1 ×ˢ A1).card + (A2 ×ˢ B2).card + (B2 ×ˢ A2).card := by
            linarith [Finset.card_union_le (A1 ×ˢ B1) (B1 ×ˢ A1)]
      _ = 2 * (A1.card * B1.card + A2.card * B2.card) := by
            simp only [Finset.card_product]
            ring
  omega

lemma vegaEdgeCount_exists_subset_avg {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (m : ℕ) (hm : m ≤ C.card) :
    ∃ A ⊆ C, A.card = m ∧ C.card ^ 2 * vegaEdgeCount G A ≤ m ^ 2 * vegaEdgeCount G C := by
  classical
  by_cases hm2 : m ≤ 1
  · obtain ⟨A, hAC, hAcard⟩ := Finset.exists_subset_card_eq hm
    refine ⟨A, hAC, hAcard, ?_⟩
    have h0 : vegaEdgeCount G A = 0 := by
      have h2 := vegaEdgeCount_eq_half_filter G A
      have hz : ∑ u ∈ A, (A.filter (fun v => G.Adj u v)).card = 0 := by
        refine Finset.sum_eq_zero (fun u hu => ?_)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv hadj
        have hne : u ≠ v := G.ne_of_adj hadj
        have hle : ({u, v} : Finset (Fin n)).card ≤ A.card :=
          Finset.card_le_card (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
        rw [Finset.card_pair hne] at hle
        omega
      omega
    rw [h0, mul_zero]
    exact Nat.zero_le _
  · have hm_gt : 1 < m := by omega
    have hc2 : 2 ≤ C.card := by omega
    have hne : (C.powersetCard m).Nonempty := by
      obtain ⟨A, hAC, hAcard⟩ := Finset.exists_subset_card_eq hm
      exact ⟨A, Finset.mem_powersetCard.mpr ⟨hAC, hAcard⟩⟩
    have hsum :
        ∑ A ∈ C.powersetCard m, (2 * vegaEdgeCount G A) =
          (C.card - 2).choose (m - 2) * (2 * vegaEdgeCount G C) := by
      have hstep : ∀ A ∈ C.powersetCard m,
          2 * vegaEdgeCount G A =
            ((C ×ˢ C).filter (fun p => G.Adj p.1 p.2)).sum
              (fun p => if p.1 ∈ A ∧ p.2 ∈ A then 1 else 0) := by
        intro A hA
        rw [vegaEdgeCount_eq_half_filter]
        have hAC : A ⊆ C := (Finset.mem_powersetCard.mp hA).1
        rw [Finset.sum_boole, Nat.cast_id]
        have hprod :
            ∑ u ∈ A, (A.filter (fun v => G.Adj u v)).card =
              ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card := by
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.card_filter]
        rw [hprod]
        congr 1
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hu, hv⟩, hadj⟩
          exact ⟨⟨⟨hAC hu, hAC hv⟩, hadj⟩, hu, hv⟩
        · rintro ⟨⟨_, hadj⟩, hu, hv⟩
          exact ⟨⟨hu, hv⟩, hadj⟩
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      have hinner : ∀ p ∈ (C ×ˢ C).filter (fun p => G.Adj p.1 p.2),
          (∑ A ∈ C.powersetCard m, if p.1 ∈ A ∧ p.2 ∈ A then 1 else 0) =
            (C.card - 2).choose (m - 2) := by
        intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hu, hv⟩, hadj⟩
        have huv : u ≠ v := G.ne_of_adj hadj
        rw [Finset.sum_boole, Nat.cast_id]
        let C' := (C.erase u).erase v
        have hC'card : C'.card = C.card - 2 := by
          have hv' : v ∈ C.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
          rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]
          omega
        have hbij :
            ((C.powersetCard m).filter (fun A => u ∈ A ∧ v ∈ A)).card =
              (C'.powersetCard (m - 2)).card := by
          refine Finset.card_bij (fun A _ => (A.erase u).erase v) ?_ ?_ ?_
          · intro A hA
            simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
            rcases hA with ⟨⟨hAC, hAcard⟩, huA, hvA⟩
            refine ⟨?_, ?_⟩
            · intro x hx
              simp only [Finset.mem_erase, C'] at hx ⊢
              exact ⟨hx.1, hx.2.1, hAC hx.2.2⟩
            · have hvA' : v ∈ A.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvA⟩
              rw [Finset.card_erase_of_mem hvA', Finset.card_erase_of_mem huA, hAcard]
              omega
          · intro A1 hA1 A2 hA2 heq
            simp only [Finset.mem_filter] at hA1 hA2
            ext x
            by_cases hxu : x = u
            · subst hxu; simp [hA1.2.1, hA2.2.1]
            · by_cases hxv : x = v
              · subst hxv; simp [hA1.2.2, hA2.2.2]
              · have hx := Finset.ext_iff.mp heq x
                simp only [Finset.mem_erase] at hx
                exact ⟨fun h => (hx.mp ⟨hxv, hxu, h⟩).2.2, fun h => (hx.mpr ⟨hxv, hxu, h⟩).2.2⟩
          · intro B hB
            simp only [Finset.mem_powersetCard] at hB
            refine ⟨insert u (insert v B), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_powersetCard]
              have hvB : v ∉ B := fun h => (Finset.mem_erase.mp (hB.1 h)).1 rfl
              have huB : u ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hB.1 h)).2).1 rfl
              have hu_vB : u ∉ insert v B := by simp [huv, huB]
              refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · intro x hx
                simp only [Finset.mem_insert] at hx
                rcases hx with rfl | rfl | hxB
                · exact hu
                · exact hv
                · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB.1 hxB))
              · rw [Finset.card_insert_of_notMem hu_vB, Finset.card_insert_of_notMem hvB, hB.2]
                omega
            · have hvB : v ∉ B := fun h => (Finset.mem_erase.mp (hB.1 h)).1 rfl
              have huB : u ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hB.1 h)).2).1 rfl
              ext x
              simp only [Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro ⟨hxv, hxu, rfl | rfl | hxB⟩
                · exact absurd rfl hxu
                · exact absurd rfl hxv
                · exact hxB
              · intro hxB
                exact ⟨fun h => hvB (h ▸ hxB), fun h => huB (h ▸ hxB), Or.inr (Or.inr hxB)⟩
        rw [hbij, Finset.card_powersetCard, hC'card]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      have hprodC :
          ((C ×ˢ C).filter (fun p => G.Adj p.1 p.2)).card = 2 * vegaEdgeCount G C := by
        rw [vegaEdgeCount_eq_half_filter, Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.card_filter]
      rw [hprodC]
    have hchoose :
        C.card.choose m * (m * (m - 1)) =
          (C.card - 2).choose (m - 2) * (C.card * (C.card - 1)) := by
      have h1 : C.card * (C.card - 1).choose (m - 1) = C.card.choose m * m := by
        cases hc : C.card with
        | zero => omega
        | succ c' =>
          cases hm' : m with
          | zero => omega
          | succ m'' =>
            simpa [Nat.succ_sub_one, mul_comm] using Nat.add_one_mul_choose_eq c' m''
      have h2 : (C.card - 1) * (C.card - 2).choose (m - 2) =
          (C.card - 1).choose (m - 1) * (m - 1) := by
        cases hc : C.card with
        | zero => omega
        | succ c' =>
          cases hc' : c' with
          | zero => omega
          | succ c'' =>
            cases hm' : m with
            | zero => omega
            | succ m'' =>
              cases hm'' : m'' with
              | zero => omega
              | succ m''' =>
                simpa [Nat.succ_sub_one, mul_comm] using Nat.add_one_mul_choose_eq c'' m'''
      have hmul : C.card * ((C.card - 1) * (C.card - 2).choose (m - 2)) =
          C.card * ((C.card - 1).choose (m - 1) * (m - 1)) := congrArg (C.card * ·) h2
      nlinarith [h1, hmul]
    have havg :
        ∃ A ∈ C.powersetCard m,
          C.card.choose m * (2 * vegaEdgeCount G A) ≤
            (C.card - 2).choose (m - 2) * (2 * vegaEdgeCount G C) := by
      by_contra h
      have h' : ∀ A ∈ C.powersetCard m,
          (C.card - 2).choose (m - 2) * (2 * vegaEdgeCount G C) <
            C.card.choose m * (2 * vegaEdgeCount G A) := by
        intro A hA
        by_contra hle
        exact h ⟨A, hA, Nat.le_of_not_lt hle⟩
      have hlt :
          ∑ A ∈ C.powersetCard m, (C.card - 2).choose (m - 2) * (2 * vegaEdgeCount G C) <
            ∑ A ∈ C.powersetCard m, C.card.choose m * (2 * vegaEdgeCount G A) :=
        Finset.sum_lt_sum_of_nonempty hne h'
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, ← Finset.mul_sum, hsum] at hlt
      omega
    rcases havg with ⟨A, hA, hle⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hAC, hAcard⟩
    refine ⟨A, hAC, hAcard, ?_⟩
    have hpos : 0 < C.card.choose m := Nat.choose_pos hm
    have hstep1 :
        C.card.choose m * (C.card * (C.card - 1) * vegaEdgeCount G A) ≤
          C.card.choose m * (m * (m - 1) * vegaEdgeCount G C) := by
      have hmul := Nat.mul_le_mul_left (C.card * (C.card - 1)) hle
      have hkey :
          (C.card * (C.card - 1)) * ((C.card - 2).choose (m - 2) * (2 * vegaEdgeCount G C)) =
            C.card.choose m * (m * (m - 1) * (2 * vegaEdgeCount G C)) := by
        calc
          (C.card * (C.card - 1)) * ((C.card - 2).choose (m - 2) * (2 * vegaEdgeCount G C))
              = ((C.card - 2).choose (m - 2) * (C.card * (C.card - 1))) * (2 * vegaEdgeCount G C) := by ring
          _ = (C.card.choose m * (m * (m - 1))) * (2 * vegaEdgeCount G C) := by rw [← hchoose]
          _ = C.card.choose m * (m * (m - 1) * (2 * vegaEdgeCount G C)) := by ring
      nlinarith
    have hstep2 :
        C.card * (C.card - 1) * vegaEdgeCount G A ≤ m * (m - 1) * vegaEdgeCount G C :=
      Nat.le_of_mul_le_mul_left hstep1 hpos
    have hsub1 : C.card * (m - 1) ≤ m * (C.card - 1) := by
      zify [show 1 ≤ C.card by omega, show 1 ≤ m by omega]
      nlinarith
    have hratio : m * (m - 1) * C.card ^ 2 ≤ m ^ 2 * (C.card * (C.card - 1)) := by
      calc
        m * (m - 1) * C.card ^ 2 = (m * C.card) * (C.card * (m - 1)) := by ring
        _ ≤ (m * C.card) * (m * (C.card - 1)) := Nat.mul_le_mul_left _ hsub1
        _ = m ^ 2 * (C.card * (C.card - 1)) := by ring
    have hmul2 :
        C.card * (C.card - 1) * (C.card ^ 2 * vegaEdgeCount G A) ≤
          C.card * (C.card - 1) * (m ^ 2 * vegaEdgeCount G C) := by
      calc
        C.card * (C.card - 1) * (C.card ^ 2 * vegaEdgeCount G A)
            = C.card ^ 2 * (C.card * (C.card - 1) * vegaEdgeCount G A) := by ring
        _ ≤ C.card ^ 2 * (m * (m - 1) * vegaEdgeCount G C) := Nat.mul_le_mul_left _ hstep2
        _ = (m * (m - 1) * C.card ^ 2) * vegaEdgeCount G C := by ring
        _ ≤ (m ^ 2 * (C.card * (C.card - 1))) * vegaEdgeCount G C := Nat.mul_le_mul_right _ hratio
        _ = C.card * (C.card - 1) * (m ^ 2 * vegaEdgeCount G C) := by ring
    exact Nat.le_of_mul_le_mul_left hmul2 (Nat.mul_pos (by omega) (by omega))


-- Module 2: Discrete Andrasfai Sparse Half Lemma

lemma amgm_5_10 (m α k : ℕ) (hα : α < m) (h : 2 * m ^ 2 < 25 * (k * (m - α))) :
    10 * α < 5 * k + 6 * m := by
  have hsq : (4 * m) ^ 2 < (5 * k + 10 * (m - α)) ^ 2 := by
    have h1 : 4 * (5 * k) * (10 * (m - α)) ≤ (5 * k + 10 * (m - α)) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((5 * k : ℤ) - 10 * ((m - α : ℕ) : ℤ))]
    nlinarith
  have hlin : 4 * m < 5 * k + 10 * (m - α) := by nlinarith
  omega

lemma andrasfai_sparse_half {n i m : ℕ} (G : SimpleGraph (Fin n))
    (hi : 2 ≤ i) (W : Finset (Fin n)) (hW : W.card = 2 * m)
    (pos : Fin n → ℕ) (hpos : ∀ u ∈ W, pos u < 3 * i - 1)
    (hadj : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v →
      i ≤ (pos v + (3 * i - 1) - pos u) % (3 * i - 1) ∧
      (pos v + (3 * i - 1) - pos u) % (3 * i - 1) ≤ 2 * i - 1) :
    ∃ Q ⊆ W, Q.card = m ∧ 25 * vegaEdgeCount G Q ≤ 2 * m ^ 2 := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨∅, Finset.empty_subset _, rfl, ?_⟩
    have h0 : vegaEdgeCount G ∅ = 0 := by
      have h2 := vegaEdgeCount_eq_half_filter G ∅
      simp at h2
      omega
    omega
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have h2m_pos : 0 < 2 * m := by omega
  set N : ℕ := 3 * i - 1 with hN_def
  have hN_pos : 0 < N := by omega
  let L : List (Fin n) := W.toList.mergeSort (fun u v => decide (pos u ≤ pos v))
  have hL_perm : L.Perm W.toList := List.mergeSort_perm W.toList _
  have hL_len : L.length = 2 * m := by
    rw [hL_perm.length_eq, Finset.length_toList, hW]
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr W.nodup_toList
  have hL_mem : ∀ u, u ∈ L ↔ u ∈ W := fun u => by
    rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_sorted : L.Pairwise (fun u v => pos u ≤ pos v) := by
    have hs := List.pairwise_mergeSort (le := fun u v : Fin n => decide (pos u ≤ pos v))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      W.toList
    exact hs.imp (by intro a b h; simpa using h)
  let w : Fin (2 * m) → Fin n := fun k => L.get (k.cast hL_len.symm)
  have hw_mem : ∀ k, w k ∈ W := fun k => (hL_mem _).mp (List.get_mem L _)
  have hw_inj : Function.Injective w := by
    intro a b hab
    have hget := (List.Nodup.get_inj_iff hL_nodup).mp hab
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  have hw_mono : ∀ a b : Fin (2 * m), a.val ≤ b.val → pos (w a) ≤ pos (w b) := by
    intro a b hab
    rcases Nat.eq_or_lt_of_le hab with heq | hlt
    · have : a = b := Fin.ext heq; subst this; exact le_rfl
    · exact List.pairwise_iff_get.mp hL_sorted (a.cast hL_len.symm) (b.cast hL_len.symm) hlt
  let sh : Fin (2 * m) → ℕ → Fin (2 * m) := fun r t =>
    ⟨(r.val + t) % (2 * m), Nat.mod_lt _ h2m_pos⟩
  have hsh_zero : ∀ r, sh r 0 = r := fun r => Fin.ext (by dsimp only [sh]; simp [Nat.mod_eq_of_lt r.isLt])
  have hsh_add : ∀ r a b, sh (sh r a) b = sh r (a + b) := fun r a b => by
    apply Fin.ext
    change ((r.val + a) % (2 * m) + b) % (2 * m) = (r.val + (a + b)) % (2 * m)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  let sp : Fin (2 * m) → ℕ → ℕ := fun r t =>
    if r.val + t < 2 * m then pos (w (sh r t)) - pos (w r)
    else N + pos (w (sh r t)) - pos (w r)
  have hsp_zero : ∀ r, sp r 0 = 0 := fun r => by
    dsimp only [sp]
    simp only [add_zero, r.isLt, ↓reduceIte, hsh_zero, Nat.sub_self]
  have hsp_mod : ∀ r t, t < 2 * m → i ≤ (pos (w (sh r t)) + N - pos (w r)) % N →
      (pos (w (sh r t)) + N - pos (w r)) % N = sp r t := by
    intro r t ht hge_i
    have hris := r.isLt
    have hr := hpos (w r) (hw_mem r)
    have hrt := hpos (w (sh r t)) (hw_mem (sh r t))
    unfold sp
    split_ifs with h
    · have hle : pos (w r) ≤ pos (w (sh r t)) := by
        apply hw_mono
        have hval : (sh r t).val = r.val + t := Nat.mod_eq_of_lt h
        omega
      have heq : pos (w (sh r t)) + N - pos (w r) = (pos (w (sh r t)) - pos (w r)) + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hle : pos (w (sh r t)) ≤ pos (w r) := by
        apply hw_mono
        have hval : (sh r t).val = r.val + t - 2 * m := by
          simp only [sh]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hlt_pos : pos (w (sh r t)) < pos (w r) := by
        by_contra hge
        have heq_pos : pos (w (sh r t)) = pos (w r) := by omega
        rw [heq_pos, show pos (w r) + N - pos (w r) = N by omega, Nat.mod_self] at hge_i
        omega
      have heq : pos (w (sh r t)) + N - pos (w r) = N + pos (w (sh r t)) - pos (w r) := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
  have hsp_add : ∀ r t1 t2, t1 ≤ t2 → t2 < 2 * m →
      sp r t2 = sp r t1 + sp (sh r t1) (t2 - t1) := by
    intro r t1 t2 h12 ht2
    have hris := r.isLt
    have hr := hpos (w r) (hw_mem r)
    have h1 := hpos (w (sh r t1)) (hw_mem (sh r t1))
    have h2 := hpos (w (sh r t2)) (hw_mem (sh r t2))
    have hsh2 : sh (sh r t1) (t2 - t1) = sh r t2 := by
      rw [hsh_add, Nat.add_sub_of_le h12]
    unfold sp
    rw [hsh2]
    by_cases hc2 : r.val + t2 < 2 * m
    · have hc1 : r.val + t1 < 2 * m := by omega
      have hsh1val : (sh r t1).val = r.val + t1 := Nat.mod_eq_of_lt hc1
      have hc3 : (sh r t1).val + (t2 - t1) < 2 * m := by omega
      have hle1 : pos (w r) ≤ pos (w (sh r t1)) := hw_mono _ _ (by omega)
      have hle2 : pos (w (sh r t1)) ≤ pos (w (sh r t2)) := by
        apply hw_mono
        have hsh2val : (sh r t2).val = r.val + t2 := Nat.mod_eq_of_lt hc2
        omega
      simp only [hc2, hc1, hc3, ↓reduceIte]
      omega
    · by_cases hc1 : r.val + t1 < 2 * m
      · have hsh1val : (sh r t1).val = r.val + t1 := Nat.mod_eq_of_lt hc1
        have hc3 : ¬ ((sh r t1).val + (t2 - t1) < 2 * m) := by omega
        have hle1 : pos (w r) ≤ pos (w (sh r t1)) := hw_mono _ _ (by omega)
        have hle2 : pos (w (sh r t2)) ≤ pos (w r) := by
          apply hw_mono
          have hsh2val : (sh r t2).val = r.val + t2 - 2 * m := by
            simp only [sh]
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [hc2, hc1, hc3, ↓reduceIte]
        omega
      · have hsh1val : (sh r t1).val = r.val + t1 - 2 * m := by
          simp only [sh]
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hc3 : (sh r t1).val + (t2 - t1) < 2 * m := by omega
        have hle1 : pos (w (sh r t1)) ≤ pos (w (sh r t2)) := by
          apply hw_mono
          have hsh2val : (sh r t2).val = r.val + t2 - 2 * m := by
            simp only [sh]
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hle2 : pos (w (sh r t2)) ≤ pos (w r) := by
          apply hw_mono
          have hsh2val : (sh r t2).val = r.val + t2 - 2 * m := by
            simp only [sh]
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [hc2, hc1, hc3, ↓reduceIte]
        omega
  have hsp_mono : ∀ r t1 t2, t1 ≤ t2 → t2 < 2 * m → sp r t1 ≤ sp r t2 := fun r t1 t2 h12 ht2 => by
    rw [hsp_add r t1 t2 h12 ht2]
    exact Nat.le_add_right _ _
  have hsp_compl : ∀ r t, 0 < t → t < 2 * m → sp r t + sp (sh r t) (2 * m - t) = N := by
    intro r t ht0 ht2
    have hris := r.isLt
    have hr := hpos (w r) (hw_mem r)
    have h1 := hpos (w (sh r t)) (hw_mem (sh r t))
    have hsh_back : sh (sh r t) (2 * m - t) = r := by
      rw [hsh_add, Nat.add_sub_of_le (by omega)]
      exact Fin.ext (by simp [sh, Nat.mod_eq_of_lt r.isLt])
    unfold sp
    rw [hsh_back]
    by_cases hc : r.val + t < 2 * m
    · have hshval : (sh r t).val = r.val + t := Nat.mod_eq_of_lt hc
      have hc2 : ¬ ((sh r t).val + (2 * m - t) < 2 * m) := by omega
      have hle : pos (w r) ≤ pos (w (sh r t)) := hw_mono _ _ (by omega)
      simp only [hc, hc2, ↓reduceIte]
      omega
    · have hshval : (sh r t).val = r.val + t - 2 * m := by
        simp only [sh]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hc2 : (sh r t).val + (2 * m - t) < 2 * m := by omega
      have hle : pos (w (sh r t)) ≤ pos (w r) := hw_mono _ _ (by omega)
      simp only [hc, hc2, ↓reduceIte]
      omega
  let arc : Fin (2 * m) → Finset (Fin n) := fun r =>
    (Finset.range m).image (fun t => w (sh r t))
  have harc_sub : ∀ r, arc r ⊆ W := by
    intro r u hu
    rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
    exact hw_mem _
  have harc_card : ∀ r, (arc r).card = m := by
    intro r
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro t1 ht1 t2 ht2 heq
    have hsh_eq := hw_inj heq
    have h1 := Finset.mem_range.mp ht1
    have h2 := Finset.mem_range.mp ht2
    have hris := r.isLt
    have hval := congrArg Fin.val hsh_eq
    simp only [sh] at hval
    by_cases c1 : r.val + t1 < 2 * m <;> by_cases c2 : r.val + t2 < 2 * m
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hval; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  by_contra hno
  have hbad : ∀ r : Fin (2 * m), 2 * m ^ 2 < 25 * vegaEdgeCount G (arc r) := by
    intro r
    by_contra hle
    exact hno ⟨arc r, harc_sub r, harc_card r, Nat.le_of_not_lt hle⟩
  let eArc : Fin (2 * m) → ℕ := fun r =>
    ((Finset.range m ×ˢ Finset.range m).filter (fun q =>
      q.1 < q.2 ∧ i ≤ sp (sh r q.1) (q.2 - q.1) ∧ sp (sh r q.1) (q.2 - q.1) ≤ 2 * i - 1)).card
  have heArc_ge : ∀ r, vegaEdgeCount G (arc r) ≤ eArc r := by
    intro r
    have h2 := vegaEdgeCount_eq_half_filter G (arc r)
    have hprod :
        ((arc r ×ˢ arc r).filter (fun q => G.Adj q.1 q.2)).card =
          ∑ u ∈ arc r, ((arc r).filter (fun v => G.Adj u v)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.card_filter]
    let S1 := (Finset.range m ×ˢ Finset.range m).filter (fun q =>
      q.1 < q.2 ∧ i ≤ sp (sh r q.1) (q.2 - q.1) ∧ sp (sh r q.1) (q.2 - q.1) ≤ 2 * i - 1)
    let S2 := (Finset.range m ×ˢ Finset.range m).filter (fun q =>
      q.2 < q.1 ∧ i ≤ sp (sh r q.2) (q.1 - q.2) ∧ sp (sh r q.2) (q.1 - q.2) ≤ 2 * i - 1)
    have hS2_card : S2.card = S1.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hq
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ hq
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(b, a), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    have hsub : (arc r ×ˢ arc r).filter (fun q => G.Adj q.1 q.2) ⊆
        (S1 ∪ S2).image (fun q => (w (sh r q.1), w (sh r q.2))) := by
      intro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, arc, Finset.mem_image] at hp ⊢
      rcases hp with ⟨⟨⟨t1, ht1, rfl⟩, ⟨t2, ht2, rfl⟩⟩, hadj_uv⟩
      have ht1m := Finset.mem_range.mp ht1
      have ht2m := Finset.mem_range.mp ht2
      have hne : t1 ≠ t2 := fun h => G.loopless.irrefl _ (h ▸ hadj_uv)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(t1, t2), Finset.mem_union_left _ ?_, rfl⟩
        simp only [S1, Finset.mem_filter, Finset.mem_product]
        have hd := hadj _ (hw_mem (sh r t1)) _ (hw_mem (sh r t2)) hadj_uv
        have hsh_eq : sh (sh r t1) (t2 - t1) = sh r t2 := by rw [hsh_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [← hsh_eq] at hd
        rw [hsp_mod (sh r t1) (t2 - t1) (by omega) hd.1] at hd
        exact ⟨⟨ht1, ht2⟩, hlt, hd⟩
      · refine ⟨(t1, t2), Finset.mem_union_right _ ?_, rfl⟩
        simp only [S2, Finset.mem_filter, Finset.mem_product]
        have hd := hadj _ (hw_mem (sh r t2)) _ (hw_mem (sh r t1)) hadj_uv.symm
        have hsh_eq : sh (sh r t2) (t1 - t2) = sh r t1 := by rw [hsh_add, Nat.add_sub_of_le (le_of_lt hgt)]
        rw [← hsh_eq] at hd
        rw [hsp_mod (sh r t2) (t1 - t2) (by omega) hd.1] at hd
        exact ⟨⟨ht1, ht2⟩, hgt, hd⟩
    have hle := Finset.card_le_card hsub
    have himg : ((S1 ∪ S2).image (fun q => (w (sh r q.1), w (sh r q.2)))).card ≤ S1.card + S2.card :=
      le_trans Finset.card_image_le (Finset.card_union_le S1 S2)
    change vegaEdgeCount G (arc r) ≤ S1.card
    omega
  have heArc_big : ∀ r, 2 * m ^ 2 < 25 * eArc r := fun r =>
    lt_of_lt_of_le (hbad r) (Nat.mul_le_mul_left 25 (heArc_ge r))
  have heArc_pos : ∀ r, 0 < eArc r := fun r => by
    have := heArc_big r
    have : 0 < 2 * m ^ 2 := by nlinarith
    omega
  have hm2 : 2 ≤ m := by
    have hne : ((Finset.range m ×ˢ Finset.range m).filter (fun q =>
      q.1 < q.2 ∧ i ≤ sp (sh ⟨0, h2m_pos⟩ q.1) (q.2 - q.1) ∧
      sp (sh ⟨0, h2m_pos⟩ q.1) (q.2 - q.1) ≤ 2 * i - 1)).Nonempty :=
      Finset.card_pos.mp (heArc_pos ⟨0, h2m_pos⟩)
    rcases hne with ⟨⟨t1, t2⟩, hq⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    omega
  have hsp_lt_2i : ∀ r, sp r (m - 1) < 2 * i := by
    intro r
    by_contra hge
    have hge' : 2 * i ≤ sp r (m - 1) := Nat.le_of_not_lt hge
    have hcompl := hsp_compl r (m - 1) (by omega) (by omega)
    have h2m_eq : 2 * m - (m - 1) = m + 1 := by omega
    rw [h2m_eq] at hcompl
    have hle1 : sp (sh r m) (m - 1) ≤ sp (sh r (m - 1)) (m + 1) := by
      have h1 := hsp_add (sh r (m - 1)) 1 m (by omega) (by omega)
      have hsh1 : sh (sh r (m - 1)) 1 = sh r m := by rw [hsh_add, Nat.sub_add_cancel hm_pos]
      rw [hsh1] at h1
      have h2 := hsp_mono (sh r (m - 1)) m (m + 1) (by omega) (by omega)
      omega
    have hsmall : sp (sh r m) (m - 1) < i := by omega
    have h0 : eArc (sh r m) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨t1, t2⟩ hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      dsimp only
      rintro ⟨h12, hlo, _⟩
      have hle2 : sp (sh (sh r m) t1) (t2 - t1) ≤ sp (sh r m) (m - 1) := by
        have ha := hsp_add (sh r m) t1 t2 (le_of_lt h12) (by omega)
        have hm1 := hsp_mono (sh r m) t2 (m - 1) (by omega) (by omega)
        omega
      omega
    have := heArc_pos (sh r m)
    omega
  let f : Fin (2 * m) → ℕ := fun a => ((Finset.Ico 1 m).filter (fun t => sp a t < i)).card
  have hf_iff : ∀ a t, t < m → (sp a t < i ↔ t ≤ f a) := by
    intro a t ht
    have hset : (Finset.Ico 1 m).filter (fun s => sp a s < i) = Finset.Ico 1 (1 + f a) := by
      have hle_m : 1 + f a ≤ m := by
        have h1 : f a ≤ (Finset.Ico 1 m).card := Finset.card_filter_le _ _
        rw [Nat.card_Ico] at h1
        omega
      have hpref : ∀ s ∈ (Finset.Ico 1 m).filter (fun s => sp a s < i),
          ∀ s', 1 ≤ s' → s' ≤ s → s' ∈ (Finset.Ico 1 m).filter (fun s => sp a s < i) := by
        intro s hs s' hs1 hss
        simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
        exact ⟨⟨hs1, by omega⟩, lt_of_le_of_lt (hsp_mono a s' s hss (by omega)) hs.2⟩
      by_contra hne
      have hcard_eq : ((Finset.Ico 1 m).filter (fun s => sp a s < i)).card = (Finset.Ico 1 (1 + f a)).card := by
        rw [Nat.card_Ico]; simp [f]
      have hsub : Finset.Ico 1 (1 + f a) ⊆ (Finset.Ico 1 m).filter (fun s => sp a s < i) := by
        intro x hx
        by_contra hxnot
        have hx1 : 1 ≤ x := (Finset.mem_Ico.mp hx).1
        have hxf : x < 1 + f a := (Finset.mem_Ico.mp hx).2
        have hsub2 : (Finset.Ico 1 m).filter (fun s => sp a s < i) ⊆ Finset.Ico 1 x := by
          intro y hy
          have hy1 : 1 ≤ y := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
          by_contra hge
          have hxy : x ≤ y := by
            simp only [Finset.mem_Ico, hy1, true_and, not_lt] at hge
            exact hge
          exact hxnot (hpref y hy x hx1 hxy)
        have hcle := Finset.card_le_card hsub2
        rw [Nat.card_Ico] at hcle
        change f a ≤ x - 1 at hcle
        omega
      exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)).symm
    by_cases ht0 : t = 0
    · subst ht0; simp only [hsp_zero, Nat.zero_le, iff_true]; omega
    · have hmem : t ∈ (Finset.Ico 1 m).filter (fun s => sp a s < i) ↔ t ∈ Finset.Ico 1 (1 + f a) := by
        rw [hset]
      simp only [Finset.mem_filter, Finset.mem_Ico] at hmem
      omega
  have hf_lt : ∀ a, 1 + f a < m := by
    intro a
    by_contra hge
    have hsp_m1 : sp a (m - 1) < i := (hf_iff a (m - 1) (by omega)).mpr (by omega)
    have h0 : eArc a = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨t1, t2⟩ hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      dsimp only
      rintro ⟨h12, hlo, _⟩
      have ha := hsp_add a t1 t2 (le_of_lt h12) (by omega)
      have hm1 := hsp_mono a t2 (m - 1) (by omega) (by omega)
      omega
    have := heArc_pos a
    omega
  let α : ℕ := Finset.univ.sup (fun a : Fin (2 * m) => 1 + f a)
  have hα_ge : ∀ a, 1 + f a ≤ α := fun a => Finset.le_sup (f := fun a : Fin (2 * m) => 1 + f a) (Finset.mem_univ a)
  have hα_exists : ∃ r0 : Fin (2 * m), 1 + f r0 = α := by
    obtain ⟨r0, _, hr0⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, h2m_pos⟩, Finset.mem_univ _⟩
      (fun a : Fin (2 * m) => 1 + f a)
    exact ⟨r0, hr0.symm⟩
  have hα_lt : α < m := by
    rcases hα_exists with ⟨r0, hr0⟩
    rw [← hr0]; exact hf_lt r0
  by_cases hcase : 5 * α < 4 * m
  · let deg : Fin (2 * m) → ℕ := fun a =>
      ((Finset.Ico 1 (2 * m)).filter (fun t => i ≤ sp a t ∧ sp a t ≤ 2 * i - 1)).card
    have hdeg_le : ∀ a, deg a ≤ α := by
      intro a
      set S := (Finset.Ico 1 (2 * m)).filter (fun t => i ≤ sp a t ∧ sp a t ≤ 2 * i - 1)
      by_cases hS : S.Nonempty
      · let t0 := S.min' hS
        have ht0_mem : t0 ∈ S := Finset.min'_mem S hS
        have ht0_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp ht0_mem).1
        have ht0_sp := (Finset.mem_filter.mp ht0_mem).2
        have hsub : S.image (fun t => t - t0) ⊆ Finset.range (1 + f (sh a t0)) := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩
          have ht_le : t0 ≤ t := Finset.min'_le S t ht
          have ht_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
          have ht_sp := (Finset.mem_filter.mp ht).2
          have hadd := hsp_add a t0 t ht_le ht_ico.2
          have hsp_lt_i : sp (sh a t0) (t - t0) < i := by omega
          have hd_lt_m : t - t0 < m := by
            by_contra hge
            have hle := hsp_mono (sh a t0) (m - 1) (t - t0) (by omega) (by omega)
            have h0 := (hf_iff (sh a t0) (m - 1) (by omega)).mp (lt_of_le_of_lt hle hsp_lt_i)
            have := hf_lt (sh a t0)
            omega
          exact Finset.mem_range.mpr (by have := (hf_iff (sh a t0) (t - t0) hd_lt_m).mp hsp_lt_i; omega)
        have hinj : Set.InjOn (fun t => t - t0) S := by
          intro t1 ht1 t2 ht2 heq
          dsimp only at heq
          have h1 := Finset.min'_le S t1 ht1
          have h2 := Finset.min'_le S t2 ht2
          omega
        calc
          deg a = S.card := rfl
          _ = (S.image (fun t => t - t0)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (1 + f (sh a t0))).card := Finset.card_le_card hsub
          _ = 1 + f (sh a t0) := Finset.card_range _
          _ ≤ α := hα_ge _
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        simp [deg, S, hS]
    let b : Fin (2 * m) → ℕ := fun a =>
      ((Finset.Ico 1 (2 * m)).filter (fun t => 2 * i ≤ sp a t)).card
    have hf_full : ∀ a : Fin (2 * m), f a = ((Finset.Ico 1 (2 * m)).filter (fun t => sp a t < i)).card := by
      intro a
      dsimp only [f]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        by_contra hge
        have hle := hsp_mono a (m - 1) t (by omega) h2
        have := (hf_iff a (m - 1) (by omega)).mp (lt_of_le_of_lt hle h3)
        have := hf_lt a
        omega
    have hfb_sum : ∑ a : Fin (2 * m), b a = ∑ a : Fin (2 * m), f a := by
      have hL : ∑ a : Fin (2 * m), b a =
          ((Finset.univ ×ˢ Finset.Ico 1 (2 * m)).filter (fun q : Fin (2 * m) × ℕ => 2 * i ≤ sp q.1 q.2)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        dsimp only [b]
        rw [Finset.card_filter]
      have hR : ∑ a : Fin (2 * m), f a =
          ((Finset.univ ×ˢ Finset.Ico 1 (2 * m)).filter (fun q : Fin (2 * m) × ℕ => sp q.1 q.2 < i)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hf_full a, Finset.card_filter]
      rw [hL, hR]
      refine Finset.card_bij (fun q _ => (sh q.1 q.2, 2 * m - q.2)) ?_ ?_ ?_
      · intro ⟨a, t⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico, true_and] at hq ⊢
        have hc := hsp_compl a t (by omega) hq.1.2
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro ⟨a1, t1⟩ h1 ⟨a2, t2⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Prod.mk.injEq] at h1 h2 heq
        have ht : t1 = t2 := by omega
        subst ht
        have ha : a1 = a2 := by
          have := congrArg (fun x => sh x (2 * m - t1)) heq.1
          simp only [hsh_add, Nat.add_sub_of_le (le_of_lt h1.1.2.2)] at this
          have h0 : ∀ x : Fin (2 * m), sh x (2 * m) = x := fun x =>
            Fin.ext (by simp [sh, Nat.mod_eq_of_lt x.isLt])
          simpa [h0] using this
        exact Prod.ext ha rfl
      · intro ⟨a, t⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico, true_and] at hq ⊢
        refine ⟨(sh a t, 2 * m - t), ?_, ?_⟩
        · dsimp only
          have hc := hsp_compl a t (by omega) hq.1.2
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · refine Prod.ext ?_ (by omega)
          rw [hsh_add, Nat.add_sub_of_le (le_of_lt hq.1.2)]
          exact Fin.ext (by simp [sh, Nat.mod_eq_of_lt a.isLt])
    have hpart : ∀ a : Fin (2 * m), f a + deg a + b a = 2 * m - 1 := by
      intro a
      set F1 := (Finset.Ico 1 (2 * m)).filter (fun t => sp a t < i)
      set F2 := (Finset.Ico 1 (2 * m)).filter (fun t => i ≤ sp a t ∧ sp a t ≤ 2 * i - 1)
      set F3 := (Finset.Ico 1 (2 * m)).filter (fun t => 2 * i ≤ sp a t)
      have hunion : (F1 ∪ F2) ∪ F3 = Finset.Ico 1 (2 * m) := by
        ext t
        simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((h | h) | h) <;> exact h.1
        · intro ht
          by_cases c1 : sp a t < i
          · exact Or.inl (Or.inl ⟨ht, c1⟩)
          · by_cases c2 : sp a t ≤ 2 * i - 1
            · exact Or.inl (Or.inr ⟨ht, by omega, c2⟩)
            · exact Or.inr ⟨ht, by omega⟩
      have hd12 : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [F1, F2, Finset.mem_filter] at h1 h2; omega
      have hd123 : Disjoint (F1 ∪ F2) F3 := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> omega
      have hcard_u : ((F1 ∪ F2) ∪ F3).card = F1.card + F2.card + F3.card := by
        rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
      rw [hunion, Nat.card_Ico] at hcard_u
      rw [hf_full a]
      change F1.card + F2.card + F3.card = 2 * m - 1
      omega
    let score : Fin (2 * m) → ℤ := fun a => 5 * (2 * (f a : ℤ) + 1) - 6 * (m : ℤ)
    have htotal_pos : 0 < ∑ a : Fin (2 * m), score a := by
      have hsum_part : ∑ a : Fin (2 * m), (f a + deg a + b a) = (2 * m) * (2 * m - 1) := by
        rw [Finset.sum_congr rfl (fun a _ => hpart a), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hsum_deg : ∑ a : Fin (2 * m), deg a ≤ (2 * m) * α := by
        calc
          ∑ a : Fin (2 * m), deg a ≤ ∑ _a : Fin (2 * m), α := Finset.sum_le_sum (fun a _ => hdeg_le a)
          _ = (2 * m) * α := by simp
      have hsum_f : (2 * m) * (2 * m - 1) ≤ 2 * (∑ a : Fin (2 * m), f a) + (2 * m) * α := by
        have : ∑ a : Fin (2 * m), (f a + deg a + b a) =
            (∑ a : Fin (2 * m), f a) + (∑ a : Fin (2 * m), deg a) + (∑ a : Fin (2 * m), b a) := by
          simp only [Finset.sum_add_distrib]
        omega
      have hsum_score : ∑ a : Fin (2 * m), score a =
          10 * (∑ a : Fin (2 * m), (f a : ℤ)) + 5 * (2 * (m : ℤ)) - 6 * (m : ℤ) * (2 * (m : ℤ)) := by
        simp only [score, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring
      rw [hsum_score]
      have hsum_fZ : (2 * (m : ℤ)) * (2 * (m : ℤ) - 1) ≤
          2 * (∑ a : Fin (2 * m), (f a : ℤ)) + (2 * (m : ℤ)) * (α : ℤ) := by
        have hnat : ((2 * m * (2 * m - 1) : ℕ) : ℤ) ≤
            ((2 * (∑ a : Fin (2 * m), f a) + 2 * m * α : ℕ) : ℤ) := by exact_mod_cast hsum_f
        have hsub : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
        push_cast at hnat
        rw [hsub] at hnat
        exact hnat
      have hcaseZ : 5 * (α : ℤ) < 4 * (m : ℤ) := by exact_mod_cast hcase
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
      nlinarith
    let v : Fin (2 * m) → ℕ := fun r =>
      ((Finset.range m).filter (fun t => t + f (sh r t) + 1 < m)).card
    have hv_iff : ∀ r t, t < m → (t + f (sh r t) + 1 < m ↔ t < v r) := by
      intro r t ht
      have hset : (Finset.range m).filter (fun s => s + f (sh r s) + 1 < m) = Finset.range (v r) := by
        have hpref : ∀ s ∈ (Finset.range m).filter (fun s => s + f (sh r s) + 1 < m),
            ∀ s', s' ≤ s → s' ∈ (Finset.range m).filter (fun s => s + f (sh r s) + 1 < m) := by
          intro s hs s' hss
          simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
          refine ⟨by omega, ?_⟩
          set d := s + f (sh r s) + 1
          have hsp_s : i ≤ sp (sh r s) (f (sh r s) + 1) := by
            by_contra hlt
            have := (hf_iff (sh r s) (f (sh r s) + 1) (by omega)).mp (Nat.lt_of_not_ge hlt)
            omega
          have hadd := hsp_add (sh r s') (s - s') (d - s') (by omega) (by omega)
          have hsh_eq : sh (sh r s') (s - s') = sh r s := by rw [hsh_add, Nat.add_sub_of_le hss]
          have hdiff : d - s' - (s - s') = f (sh r s) + 1 := by omega
          rw [hsh_eq, hdiff] at hadd
          have hsp_s' : i ≤ sp (sh r s') (d - s') := by omega
          have hlt_d : f (sh r s') < d - s' := by
            by_contra hge
            have := (hf_iff (sh r s') (d - s') (by omega)).mpr (by omega)
            omega
          omega
        have hcard_eq : ((Finset.range m).filter (fun s => s + f (sh r s) + 1 < m)).card = (Finset.range (v r)).card := by
          rw [Finset.card_range]
        have hsub : Finset.range (v r) ⊆ (Finset.range m).filter (fun s => s + f (sh r s) + 1 < m) := by
          intro x hx
          by_contra hxnot
          have hxv : x < v r := Finset.mem_range.mp hx
          have hsub2 : (Finset.range m).filter (fun s => s + f (sh r s) + 1 < m) ⊆ Finset.range x := by
            intro y hy
            by_contra hge
            have hxy : x ≤ y := by simpa using hge
            exact hxnot (hpref y hy x hxy)
          have hcle := Finset.card_le_card hsub2
          rw [Finset.card_range] at hcle
          change v r ≤ x at hcle
          omega
        exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)).symm
      have hmem : t ∈ (Finset.range m).filter (fun s => s + f (sh r s) + 1 < m) ↔ t ∈ Finset.range (v r) := by
        rw [hset]
      simp only [Finset.mem_filter, Finset.mem_range, ht, true_and] at hmem
      exact hmem
    have hv_pos : ∀ r, 0 < v r := fun r => by
      have h0 : 0 + f (sh r 0) + 1 < m := by rw [hsh_zero]; have := hf_lt r; omega
      exact (hv_iff r 0 hm_pos).mp h0
    have hv_le : ∀ r, v r ≤ m := fun r => by
      calc
        v r ≤ (Finset.range m).card := Finset.card_filter_le _ _
        _ = m := Finset.card_range m
    have heArc_eq : ∀ r, eArc r = ∑ t ∈ Finset.range (v r), (m - 1 - t - f (sh r t)) := by
      intro r
      have h1 : eArc r = ∑ t ∈ Finset.range m,
          ((Finset.range m).filter (fun s => t < s ∧ i ≤ sp (sh r t) (s - t) ∧ sp (sh r t) (s - t) ≤ 2 * i - 1)).card := by
        unfold eArc
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.card_filter]
      rw [h1]
      have hterm : ∀ t ∈ Finset.range m,
          ((Finset.range m).filter (fun s => t < s ∧ i ≤ sp (sh r t) (s - t) ∧ sp (sh r t) (s - t) ≤ 2 * i - 1)).card =
            if t < v r then m - 1 - t - f (sh r t) else 0 := by
        intro t ht
        have htm := Finset.mem_range.mp ht
        have hset : (Finset.range m).filter (fun s => t < s ∧ i ≤ sp (sh r t) (s - t) ∧ sp (sh r t) (s - t) ≤ 2 * i - 1) =
            Finset.Ico (t + f (sh r t) + 1) m := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨hsm, hts, hlo, _⟩
            refine ⟨?_, hsm⟩
            by_contra hlt
            have := (hf_iff (sh r t) (s - t) (by omega)).mpr (by omega)
            omega
          · rintro ⟨hlo, hsm⟩
            have hts : t < s := by omega
            have hsp_hi : sp (sh r t) (s - t) ≤ 2 * i - 1 := by
              have hle1 := hsp_mono (sh r t) (s - t) (m - 1) (by omega) (by omega)
              have hlt2 := hsp_lt_2i (sh r t)
              omega
            have hsp_lo : i ≤ sp (sh r t) (s - t) := by
              by_contra hlt
              have := (hf_iff (sh r t) (s - t) (by omega)).mp (by omega)
              omega
            exact ⟨hsm, hts, hsp_lo, hsp_hi⟩
        rw [hset, Nat.card_Ico]
        split_ifs with htv
        · have hlt := (hv_iff r t htm).mpr htv
          omega
        · have hge : ¬ (t + f (sh r t) + 1 < m) := fun h => htv ((hv_iff r t htm).mp h)
          omega
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfil : (Finset.range m).filter (fun t => t < v r) = Finset.range (v r) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]
        have := hv_le r; omega
      rw [hfil]
    have hblock_neg : ∀ r : Fin (2 * m),
        ∑ t ∈ Finset.range (v r), score (sh r t) < 0 := by
      intro r
      have he := heArc_eq r
      have hsum_nat :
          2 * eArc r + 2 * (∑ t ∈ Finset.range (v r), f (sh r t)) + v r * (v r + 1) =
            2 * v r * m := by
        have htri : 2 * ∑ t ∈ Finset.range (v r), t = v r * (v r - 1) := by
          induction (v r) with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            cases k with
            | zero => simp
            | succ k' => simp; ring
        have hstep : ∀ t ∈ Finset.range (v r),
            (m - 1 - t - f (sh r t)) + f (sh r t) + t + 1 = m := by
          intro t ht
          have htv := Finset.mem_range.mp ht
          have htm : t < m := lt_of_lt_of_le htv (hv_le r)
          have hlt := (hv_iff r t htm).mpr htv
          omega
        have hsum1 : ∑ t ∈ Finset.range (v r), ((m - 1 - t - f (sh r t)) + f (sh r t) + t + 1) =
            v r * m := by
          rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, smul_eq_mul]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum1
        rw [← he] at hsum1
        have hv1 := hv_pos r
        have h2 : 2 * v r + v r * (v r - 1) = v r * (v r + 1) := by
          cases hv : v r with
          | zero => omega
          | succ k => simp; ring
        have h3 : 2 * (v r * m) = 2 * v r * m := by ring
        omega
      have hsum_score : ∑ t ∈ Finset.range (v r), score (sh r t) =
          10 * (∑ t ∈ Finset.range (v r), (f (sh r t) : ℤ)) + 5 * (v r : ℤ) - 6 * (m : ℤ) * (v r : ℤ) := by
        simp only [score, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_range]
        ring
      rw [hsum_score]
      have hnatZ : 2 * (eArc r : ℤ) + 2 * (∑ t ∈ Finset.range (v r), (f (sh r t) : ℤ)) +
          (v r : ℤ) * ((v r : ℤ) + 1) = 2 * (v r : ℤ) * (m : ℤ) := by
        exact_mod_cast hsum_nat
      have hbigZ : 2 * (m : ℤ) ^ 2 < 25 * (eArc r : ℤ) := by exact_mod_cast heArc_big r
      nlinarith [sq_nonneg (5 * (v r : ℤ) - 2 * (m : ℤ))]
    let step : Fin (2 * m) → Fin (2 * m) := fun r => sh r (v r)
    have hcycle : ∃ (r0 : Fin (2 * m)) (L : ℕ), 0 < L ∧ step^[L] r0 = r0 := by
      have hnotinj : ¬ Function.Injective (fun k : ℕ => step^[k] ⟨0, h2m_pos⟩) :=
        fun h => absurd (Infinite.of_injective _ h) (not_infinite_iff_finite.mpr inferInstance)
      simp only [Function.Injective, not_forall] at hnotinj
      rcases hnotinj with ⟨a, b, hab, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨step^[a] ⟨0, h2m_pos⟩, b - a, by omega, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hab]
      · refine ⟨step^[b] ⟨0, h2m_pos⟩, a - b, by omega, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hab]
    rcases hcycle with ⟨r0, L, hLpos, hLcyc⟩
    let posSeq : ℕ → ℕ := Nat.rec 0 (fun k acc => acc + v (sh r0 acc))
    have hposSeq_sh : ∀ k, sh r0 (posSeq k) = step^[k] r0 := by
      intro k
      induction k with
      | zero => simp [posSeq, hsh_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change sh r0 (posSeq k + v (sh r0 (posSeq k))) = step (step^[k] r0)
        rw [← hsh_add, ih]
    have hposSeq_mod : posSeq L % (2 * m) = 0 := by
      have h1 := hposSeq_sh L
      rw [hLcyc] at h1
      have hval := congrArg Fin.val h1
      simp only [sh] at hval
      have hmod : (r0.val + posSeq L) % (2 * m) = r0.val % (2 * m) := by
        rw [hval, Nat.mod_eq_of_lt r0.isLt]
      have h2 : (r0.val + posSeq L % (2 * m)) % (2 * m) = r0.val % (2 * m) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod]
      have hlt1 := Nat.mod_lt (posSeq L) h2m_pos
      have hr0 := r0.isLt
      by_cases hc : r0.val + posSeq L % (2 * m) < 2 * m
      · rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hr0] at h2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hr0] at h2; omega
    have hposSeq_pos : 0 < posSeq L := by
      cases L with
      | zero => omega
      | succ k =>
        have h1 : posSeq 0 < posSeq 1 := by simp [posSeq]; exact hv_pos _
        have hmono : ∀ a b, a ≤ b → posSeq a ≤ posSeq b := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | step _ ih => exact le_trans ih (Nat.le_add_right _ _)
        exact lt_of_lt_of_le h1 (hmono 1 (k + 1) (by omega))
    obtain ⟨w_cnt, hw_eq⟩ : ∃ w_cnt : ℕ, 0 < w_cnt ∧ posSeq L = w_cnt * (2 * m) := by
      have hdvd : 2 * m ∣ posSeq L := Nat.dvd_of_mod_eq_zero hposSeq_mod
      refine ⟨posSeq L / (2 * m), Nat.div_pos (Nat.le_of_dvd hposSeq_pos hdvd) h2m_pos,
        (Nat.div_mul_cancel hdvd).symm⟩
    have hsum_blocks : ∑ k ∈ Finset.range L, ∑ t ∈ Finset.range (v (sh r0 (posSeq k))),
        score (sh (sh r0 (posSeq k)) t) = ∑ s ∈ Finset.range (posSeq L), score (sh r0 s) := by
      clear hposSeq_mod hposSeq_pos hw_eq hLcyc hLpos
      induction L with
      | zero => simp [posSeq]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        change (∑ s ∈ Finset.range (posSeq k), score (sh r0 s)) +
            (∑ t ∈ Finset.range (v (sh r0 (posSeq k))), score (sh (sh r0 (posSeq k)) t)) =
          ∑ s ∈ Finset.range (posSeq k + v (sh r0 (posSeq k))), score (sh r0 s)
        rw [Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [hsh_add]
    have hsum_wrap : ∀ c : ℕ, ∑ s ∈ Finset.range (c * (2 * m)), score (sh r0 s) =
        (c : ℤ) * ∑ a : Fin (2 * m), score a := by
      intro c
      induction c with
      | zero => simp
      | succ c ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih]
        have hperiod : ∑ t ∈ Finset.range (2 * m), score (sh r0 (c * (2 * m) + t)) =
            ∑ a : Fin (2 * m), score a := by
          refine Finset.sum_bij (fun t _ => sh r0 (c * (2 * m) + t))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro t1 ht1 t2 ht2 heq
            have h1 := Finset.mem_range.mp ht1
            have h2 := Finset.mem_range.mp ht2
            have hr0 := r0.isLt
            have hval := congrArg Fin.val heq
            simp only [sh] at hval
            have hmod : (r0.val + t1) % (2 * m) = (r0.val + t2) % (2 * m) := by
              have hA : (r0.val + (c * (2 * m) + t1)) % (2 * m) = (r0.val + t1) % (2 * m) := by
                rw [show r0.val + (c * (2 * m) + t1) = (r0.val + t1) + c * (2 * m) by ring, Nat.add_mul_mod_self_right]
              have hB : (r0.val + (c * (2 * m) + t2)) % (2 * m) = (r0.val + t2) % (2 * m) := by
                rw [show r0.val + (c * (2 * m) + t2) = (r0.val + t2) + c * (2 * m) by ring, Nat.add_mul_mod_self_right]
              rw [← hA, ← hB, hval]
            by_cases c1 : r0.val + t1 < 2 * m <;> by_cases c2 : r0.val + t2 < 2 * m
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
            · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hmod; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · intro a _
            refine ⟨(a.val + 2 * m - r0.val) % (2 * m), Finset.mem_range.mpr (Nat.mod_lt _ h2m_pos), ?_⟩
            apply Fin.ext
            simp only [sh]
            have hA : (r0.val + (c * (2 * m) + (a.val + 2 * m - r0.val) % (2 * m))) % (2 * m) =
                (r0.val + (a.val + 2 * m - r0.val)) % (2 * m) := by
              rw [show r0.val + (c * (2 * m) + (a.val + 2 * m - r0.val) % (2 * m)) =
                    (r0.val + (a.val + 2 * m - r0.val) % (2 * m)) + c * (2 * m) by ring,
                  Nat.add_mul_mod_self_right, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hA, show r0.val + (a.val + 2 * m - r0.val) = a.val + 2 * m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        rw [hperiod]
        push_cast
        ring
    have hneg_total : ∑ k ∈ Finset.range L, ∑ t ∈ Finset.range (v (sh r0 (posSeq k))),
        score (sh (sh r0 (posSeq k)) t) < 0 := by
      have hne : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr hLpos⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne (fun k _ => hblock_neg (sh r0 (posSeq k)))
      simpa using hlt
    rw [hsum_blocks, hw_eq.2, hsum_wrap] at hneg_total
    have hwZ : (0 : ℤ) < (w_cnt : ℤ) := by exact_mod_cast hw_eq.1
    nlinarith
  · have hα_big : 4 * m ≤ 5 * α := by omega
    rcases hα_exists with ⟨r0, hr0⟩
    let Lset := (Finset.range α).filter (fun t => ∃ s, α ≤ s ∧ s < m ∧ i ≤ sp (sh r0 t) (s - t))
    let rL := sh r0 (α + m)
    let Rset := (Finset.range α).filter (fun t =>
      ∃ u, u < m - α ∧ i ≤ sp (sh rL u) (m - α + t - u))
    have heR0_le : eArc r0 ≤ Lset.card * (m - α) := by
      have hsub : (Finset.range m ×ˢ Finset.range m).filter (fun q =>
          q.1 < q.2 ∧ i ≤ sp (sh r0 q.1) (q.2 - q.1) ∧ sp (sh r0 q.1) (q.2 - q.1) ≤ 2 * i - 1) ⊆
          Lset ×ˢ Finset.Ico α m := by
        intro ⟨t1, t2⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico, Lset] at hq ⊢
        rcases hq with ⟨⟨h1, h2⟩, h12, hlo, _⟩
        have h1lt : t1 < α := by
          by_contra hge
          have hsp_α : i ≤ sp r0 α := by
            by_contra hlt
            have := (hf_iff r0 α hα_lt).mp (by omega)
            omega
          have hadd1 := hsp_add r0 α t1 (by omega) (by omega)
          have hadd2 := hsp_add r0 t1 t2 (le_of_lt h12) (by omega)
          have hm1 := hsp_mono r0 t2 (m - 1) (by omega) (by omega)
          have h2i := hsp_lt_2i r0
          omega
        have h2ge : α ≤ t2 := by
          by_contra hlt
          have hadd := hsp_add r0 t1 t2 (le_of_lt h12) (by omega)
          have hsp_t2 : sp r0 t2 < i := (hf_iff r0 t2 (by omega)).mpr (by omega)
          omega
        exact ⟨⟨h1lt, t2, h2ge, h2, hlo⟩, h2ge, h2⟩
      calc
        eArc r0 ≤ (Lset ×ˢ Finset.Ico α m).card := Finset.card_le_card hsub
        _ = Lset.card * (m - α) := by rw [Finset.card_product, Nat.card_Ico]
    have heRL_le : eArc rL ≤ (m - α) * Rset.card := by
      have hsub : (Finset.range m ×ˢ Finset.range m).filter (fun q =>
          q.1 < q.2 ∧ i ≤ sp (sh rL q.1) (q.2 - q.1) ∧ sp (sh rL q.1) (q.2 - q.1) ≤ 2 * i - 1) ⊆
          Finset.range (m - α) ×ˢ (Rset.image (fun t => m - α + t)) := by
        intro ⟨u1, u2⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Rset] at hq ⊢
        rcases hq with ⟨⟨h1, h2⟩, h12, hlo, _⟩
        have hsh_r0 : sh rL (m - α) = r0 := by
          simp only [rL, hsh_add]
          rw [show α + m + (m - α) = 2 * m by omega]
          exact Fin.ext (by simp [sh, Nat.mod_eq_of_lt r0.isLt])
        have h1lt : u1 < m - α := by
          by_contra hge
          have hsh_eq : sh rL u1 = sh r0 (u1 - (m - α)) := by
            calc
              sh rL u1 = sh rL ((m - α) + (u1 - (m - α))) := by rw [Nat.add_sub_of_le (by omega)]
              _ = sh (sh rL (m - α)) (u1 - (m - α)) := (hsh_add rL _ _).symm
              _ = sh r0 (u1 - (m - α)) := by rw [hsh_r0]
          have hadd := hsp_add r0 (u1 - (m - α)) (u2 - (m - α)) (by omega) (by omega)
          have hsp_u2 : sp r0 (u2 - (m - α)) < i := (hf_iff r0 (u2 - (m - α)) (by omega)).mpr (by omega)
          rw [← hsh_eq, show u2 - (m - α) - (u1 - (m - α)) = u2 - u1 by omega] at hadd
          omega
        have h2ge : m - α ≤ u2 := by
          by_contra hlt
          have hsp_mα : i ≤ sp (sh rL (m - α - 1)) α := by
            by_contra hlt_i
            have := (hf_iff (sh rL (m - α - 1)) α hα_lt).mp (by omega)
            have := hα_ge (sh rL (m - α - 1))
            omega
          have hadd1 := hsp_add rL u1 u2 (le_of_lt h12) (by omega)
          have hadd2 := hsp_add rL u2 (m - α - 1) (by omega) (by omega)
          have hadd3 := hsp_add rL (m - α - 1) (m - 1) (by omega) (by omega)
          rw [show m - 1 - (m - α - 1) = α by omega] at hadd3
          have h2i := hsp_lt_2i rL
          omega
        refine ⟨h1lt, u2 - (m - α), ⟨by omega, u1, h1lt, ?_⟩, by omega⟩
        simpa [show m - α + (u2 - (m - α)) = u2 by omega] using hlo
      calc
        eArc rL ≤ (Finset.range (m - α) ×ˢ (Rset.image (fun t => m - α + t))).card :=
          Finset.card_le_card hsub
        _ = (m - α) * (Rset.image (fun t => m - α + t)).card := by
          rw [Finset.card_product, Finset.card_range]
        _ ≤ (m - α) * Rset.card := Nat.mul_le_mul_left _ Finset.card_image_le
    have hdisj : Disjoint Lset Rset := by
      rw [Finset.disjoint_left]
      intro t htL htR
      simp only [Lset, Rset, Finset.mem_filter, Finset.mem_range] at htL htR
      rcases htL with ⟨htα, s, hsα, hsm, hs_sp⟩
      rcases htR with ⟨_, u, hum, hu_sp⟩
      have hsh_r0 : sh rL (m - α) = r0 := by
        simp only [rL, hsh_add]
        rw [show α + m + (m - α) = 2 * m by omega]
        exact Fin.ext (by simp [sh, Nat.mod_eq_of_lt r0.isLt])
      have hsh_t : sh rL (m - α + t) = sh r0 t := by rw [← hsh_add, hsh_r0]
      have hadd_us := hsp_add (sh rL u) (m - α + t - u) (m - α + s - u) (by omega) (by omega)
      have hsh_ut : sh (sh rL u) (m - α + t - u) = sh r0 t := by
        rw [hsh_add, show u + (m - α + t - u) = m - α + t by omega, hsh_t]
      rw [hsh_ut, show m - α + s - u - (m - α + t - u) = s - t by omega] at hadd_us
      have h2i_us : 2 * i ≤ sp (sh rL u) (m - α + s - u) := by omega
      have hcompl_us := hsp_compl (sh rL u) (m - α + s - u) (by omega) (by omega)
      have hsh_s : sh (sh rL u) (m - α + s - u) = sh r0 s := by
        rw [hsh_add, show u + (m - α + s - u) = m - α + s by omega, ← hsh_add, hsh_r0]
      rw [hsh_s] at hcompl_us
      have hsp_back : sp (sh r0 s) (2 * m - (m - α + s - u)) < i := by omega
      have hle_α : sp (sh r0 s) α < i :=
        lt_of_le_of_lt (hsp_mono (sh r0 s) α (2 * m - (m - α + s - u)) (by omega) (by omega)) hsp_back
      have hcontra := (hf_iff (sh r0 s) α hα_lt).mp hle_α
      have := hα_ge (sh r0 s)
      omega
    have hcard_sum : Lset.card + Rset.card ≤ α := by
      have hunion : Lset ∪ Rset ⊆ Finset.range α := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hle
      exact hle
    have hLbig : 2 * m ^ 2 < 25 * (Lset.card * (m - α)) :=
      lt_of_lt_of_le (heArc_big r0) (Nat.mul_le_mul_left 25 heR0_le)
    have hRbig : 2 * m ^ 2 < 25 * (Rset.card * (m - α)) := by
      have := lt_of_lt_of_le (heArc_big rL) (Nat.mul_le_mul_left 25 heRL_le)
      rwa [mul_comm (m - α) Rset.card] at this
    have hL5 := amgm_5_10 m α Lset.card hα_lt hLbig
    have hR5 := amgm_5_10 m α Rset.card hα_lt hRbig
    omega


-- Module 3: Vega Blowup Infrastructure, Fact 4.1, Prop 4.2, Prop 4.3

def vClass {n i : ℕ} (f : Fin n → VegaVertex i) (v : VegaVertex i) : Finset (Fin n) :=
  Finset.univ.filter (fun u => f u = v)

def vSize {n i : ℕ} (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  (vClass f v).card

def borderColor {i : ℕ} : VegaVertex i → Option VegaColor
  | .red _ => some .red
  | .blue _ => some .blue
  | .green _ => some .green
  | _ => none

def vBorder {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) : Finset (Fin n) :=
  Finset.univ.filter (fun u => borderColor (f u) = some c)

def vBorderAll {n i : ℕ} (f : Fin n → VegaVertex i) : Finset (Fin n) :=
  Finset.univ.filter (fun u => (borderColor (f u)).isSome)

def isNX {i : ℕ} : VegaVertex i → Bool
  | .cycleX _ => true
  | .apexY => true
  | _ => false

def isNY {i : ℕ} : VegaVertex i → Bool
  | .cycleY _ => true
  | .apexX => true
  | _ => false

def vNX {n i : ℕ} (f : Fin n → VegaVertex i) : Finset (Fin n) :=
  Finset.univ.filter (fun u => isNX (f u) = true)

def vNY {n i : ℕ} (f : Fin n → VegaVertex i) : Finset (Fin n) :=
  Finset.univ.filter (fun u => isNY (f u) = true)

def vegaFwdBool {i : ℕ} : VegaVertex i → VegaVertex i → Bool
  | .red j, .blue k => decide (j.val ≤ k.val)
  | .blue k, .green l => decide (k.val ≤ l.val)
  | .green l, .red j => decide (l.val < j.val)
  | .red _, .cycleX c | .red _, .cycleY c => decide (c = .red)
  | .blue _, .cycleX c | .blue _, .cycleY c => decide (c = .blue)
  | .green _, .cycleX c | .green _, .cycleY c => decide (c = .green)
  | .cycleX c, .cycleY d => decide (c ≠ d)
  | .apexX, .cycleX _ | .apexY, .cycleY _ | .apexX, .apexY => true
  | _, _ => false

lemma vegaFwdBool_iff {i : ℕ} (u v : VegaVertex i) :
    vegaFwdBool u v = true ↔ VegaForward u v := by
  cases u <;> cases v <;> simp [vegaFwdBool, VegaForward]

def vDeg {n i : ℕ} (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  (Finset.univ.filter (fun u => (vegaFwdBool v (f u) || vegaFwdBool (f u) v) = true)).card

def vSlack3 {n i : ℕ} (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  3 * vDeg f v - n

def vColSlack3 {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) : ℕ :=
  vSlack3 f (.cycleX c) + vSlack3 f (.cycleY c)

lemma vBorderAll_card {n i : ℕ} (f : Fin n → VegaVertex i) :
    (vBorderAll f).card =
      (vBorder f .red).card + (vBorder f .blue).card + (vBorder f .green).card := by
  have h1 : vBorderAll f = (vBorder f .red ∪ vBorder f .blue) ∪ vBorder f .green := by
    ext u
    simp only [vBorderAll, vBorder, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases borderColor (f u) with
    | none => simp
    | some c => cases c <;> simp
  have hd1 : Disjoint (vBorder f .red) (vBorder f .blue) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp [vBorder] at h1 h2; rw [h1] at h2; cases h2
  have hd2 : Disjoint (vBorder f .red ∪ vBorder f .blue) (vBorder f .green) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vBorder, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> (rw [h1] at h2; cases h2)
  rw [h1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

lemma vNX_card {n i : ℕ} (f : Fin n → VegaVertex i) :
    (vNX f).card =
      vSize f (.cycleX .red) + vSize f (.cycleX .blue) + vSize f (.cycleX .green) + vSize f .apexY := by
  have h : vNX f =
      ((vClass f (.cycleX .red) ∪ vClass f (.cycleX .blue)) ∪ vClass f (.cycleX .green)) ∪ vClass f .apexY := by
    ext u
    simp only [vNX, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases f u with
    | cycleX c => cases c <;> simp [isNX]
    | apexY => simp [isNX]
    | _ => simp [isNX]
  have hd1 : Disjoint (vClass f (.cycleX .red)) (vClass f (.cycleX .blue)) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp [vClass] at h1 h2; rw [h1] at h2; cases h2
  have hd2 : Disjoint (vClass f (.cycleX .red) ∪ vClass f (.cycleX .blue)) (vClass f (.cycleX .green)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> (rw [h1] at h2; cases h2)
  have hd3 : Disjoint ((vClass f (.cycleX .red) ∪ vClass f (.cycleX .blue)) ∪ vClass f (.cycleX .green))
      (vClass f .apexY) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> (rw [h1] at h2; cases h2)
  rw [h, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rfl

lemma vNY_card {n i : ℕ} (f : Fin n → VegaVertex i) :
    (vNY f).card =
      vSize f (.cycleY .red) + vSize f (.cycleY .blue) + vSize f (.cycleY .green) + vSize f .apexX := by
  have h : vNY f =
      ((vClass f (.cycleY .red) ∪ vClass f (.cycleY .blue)) ∪ vClass f (.cycleY .green)) ∪ vClass f .apexX := by
    ext u
    simp only [vNY, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases f u with
    | cycleY c => cases c <;> simp [isNY]
    | apexX => simp [isNY]
    | _ => simp [isNY]
  have hd1 : Disjoint (vClass f (.cycleY .red)) (vClass f (.cycleY .blue)) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp [vClass] at h1 h2; rw [h1] at h2; cases h2
  have hd2 : Disjoint (vClass f (.cycleY .red) ∪ vClass f (.cycleY .blue)) (vClass f (.cycleY .green)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> (rw [h1] at h2; cases h2)
  have hd3 : Disjoint ((vClass f (.cycleY .red) ∪ vClass f (.cycleY .blue)) ∪ vClass f (.cycleY .green))
      (vClass f .apexX) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> (rw [h1] at h2; cases h2)
  rw [h, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rfl

lemma vTotal_partition {n i : ℕ} (f : Fin n → VegaVertex i) :
    (vBorderAll f).card + (vNX f).card + (vNY f).card = n := by
  have hunion : (vBorderAll f ∪ vNX f) ∪ vNY f = Finset.univ := by
    ext u
    simp only [vBorderAll, vNX, vNY, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f u <;> simp [borderColor, isNX, isNY]
  have hd1 : Disjoint (vBorderAll f) (vNX f) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vBorderAll, vNX, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases hfu : f u <;> simp [hfu, borderColor, isNX, isNY] at h1 h2
  have hd2 : Disjoint (vBorderAll f ∪ vNX f) (vNY f) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vBorderAll, vNX, vNY, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> (cases hfu : f u <;> simp [hfu, borderColor, isNX, isNY] at h1 h2)
  have hcard : ((vBorderAll f ∪ vNX f) ∪ vNY f).card = (Finset.univ : Finset (Fin n)).card := by
    rw [hunion]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

lemma vDeg_gt_third {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G)
    (v : VegaVertex i) (hv : VegaAllowed dY dR v) :
    n < 3 * vDeg f v := by
  classical
  rcases hb.2.1 v hv with ⟨u, hfu⟩
  have hns : G.neighborSet u = (↑(Finset.univ.filter (fun w => (vegaFwdBool v (f w) || vegaFwdBool (f w) v) = true)) : Set (Fin n)) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.or_eq_true, vegaFwdBool_iff]
    rw [hb.2.2 u w, hfu]
    constructor
    · intro h; exact h.2.2
    · intro h; exact ⟨hv, hb.1 w, h⟩
  have hnc := hdeg u
  rw [hns, Set.ncard_coe_finset] at hnc
  exact hnc

lemma vDeg_eq_add_slack3 {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G)
    (v : VegaVertex i) (hv : VegaAllowed dY dR v) :
    3 * vDeg f v = n + vSlack3 f v := by
  have h := vDeg_gt_third hb hdeg v hv
  unfold vSlack3
  omega

lemma vDeg_cycleX {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    vDeg f (.cycleX c) = (vBorder f c).card + (vNY f).card - vSize f (.cycleY c) := by
  have hsub : vClass f (.cycleY c) ⊆ vNY f := by
    intro u hu; simp only [vClass, vNY, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rw [hu]; rfl
  have hdisj : Disjoint (vBorder f c) (vNY f \ vClass f (.cycleY c)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vBorder, vNY, vClass, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases hfu : f u <;> simp [hfu, borderColor, isNY] at h1 h2
  have heq : Finset.univ.filter (fun u => (vegaFwdBool (.cycleX c) (f u) || vegaFwdBool (f u) (.cycleX c)) = true) =
      vBorder f c ∪ (vNY f \ vClass f (.cycleY c)) := by
    ext u
    simp only [vBorder, vNY, vClass, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases hfu : f u with
    | red _ => simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY, Option.some.injEq,
        reduceCtorEq, false_or, or_false, and_true, true_and, not_false_eq_true]; exact eq_comm
    | blue _ => simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY, Option.some.injEq,
        reduceCtorEq, false_or, or_false, and_true, true_and, not_false_eq_true]; exact eq_comm
    | green _ => simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY, Option.some.injEq,
        reduceCtorEq, false_or, or_false, and_true, true_and, not_false_eq_true]; exact eq_comm
    | cycleX _ => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY]
    | cycleY d =>
      simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, or_false, borderColor, isNY, reduceCtorEq, false_or, true_and,
        VegaVertex.cycleY.injEq, ne_comm]
    | apexX => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY]
    | apexY => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY]
  unfold vDeg
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub]
  have hle : vSize f (.cycleY c) ≤ (vNY f).card := Finset.card_le_card hsub
  change (vBorder f c).card + ((vNY f).card - vSize f (.cycleY c)) =
    (vBorder f c).card + (vNY f).card - vSize f (.cycleY c)
  omega

lemma vDeg_cycleY {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    vDeg f (.cycleY c) = (vBorder f c).card + (vNX f).card - vSize f (.cycleX c) := by
  have hsub : vClass f (.cycleX c) ⊆ vNX f := by
    intro u hu; simp only [vClass, vNX, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rw [hu]; rfl
  have hdisj : Disjoint (vBorder f c) (vNX f \ vClass f (.cycleX c)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vBorder, vNX, vClass, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases hfu : f u <;> simp [hfu, borderColor, isNX] at h1 h2
  have heq : Finset.univ.filter (fun u => (vegaFwdBool (.cycleY c) (f u) || vegaFwdBool (f u) (.cycleY c)) = true) =
      vBorder f c ∪ (vNX f \ vClass f (.cycleX c)) := by
    ext u
    simp only [vBorder, vNX, vClass, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases hfu : f u with
    | red _ => simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY, Option.some.injEq,
        reduceCtorEq, false_or, or_false, and_true, true_and, not_false_eq_true]; exact eq_comm
    | blue _ => simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY, Option.some.injEq,
        reduceCtorEq, false_or, or_false, and_true, true_and, not_false_eq_true]; exact eq_comm
    | green _ => simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY, Option.some.injEq,
        reduceCtorEq, false_or, or_false, and_true, true_and, not_false_eq_true]; exact eq_comm
    | cycleX d =>
      simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, false_or, borderColor, isNX, reduceCtorEq, true_and,
        VegaVertex.cycleX.injEq]
    | cycleY _ => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY]
    | apexX => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY]
    | apexY => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor, isNX, isNY]
  unfold vDeg
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub]
  have hle : vSize f (.cycleX c) ≤ (vNX f).card := Finset.card_le_card hsub
  change (vBorder f c).card + ((vNX f).card - vSize f (.cycleX c)) =
    (vBorder f c).card + (vNX f).card - vSize f (.cycleX c)
  omega

lemma vDeg_apexX {n i : ℕ} (f : Fin n → VegaVertex i) :
    vDeg f .apexX = (vNX f).card := by
  unfold vDeg vNX
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases f u <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, isNX, isNY]

lemma vDeg_apexY {n i : ℕ} (f : Fin n → VegaVertex i) :
    vDeg f .apexY = (vNY f).card := by
  unfold vDeg vNY
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases f u <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, isNX, isNY]

lemma vSize_apexY_zero_of_dY {n i : ℕ} {G : SimpleGraph (Fin n)} {dR : Bool}
    {f : Fin n → VegaVertex i} (hb : VegaBlowup G true dR f) :
    vSize f .apexY = 0 := by
  rw [vSize, vClass, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hfu
  have ha := hb.1 u
  rw [hfu] at ha
  simp [VegaAllowed] at ha

lemma vDeg_cycleX_add {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    vDeg f (.cycleX c) + vSize f (.cycleY c) = (vBorder f c).card + (vNY f).card := by
  have h := vDeg_cycleX f c
  have hny := vNY_card f
  cases c <;> omega

lemma vDeg_cycleY_add {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    vDeg f (.cycleY c) + vSize f (.cycleX c) = (vBorder f c).card + (vNX f).card := by
  have h := vDeg_cycleY f c
  have hnx := vNX_card f
  cases c <;> omega

lemma fact41_i {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G) :
    vColSlack3 f .red + vColSlack3 f .blue + vColSlack3 f .green =
      3 * (vSize f .apexX + vSize f .apexY) := by
  have hx : ∀ c, 3 * vDeg f (.cycleX c) = n + vSlack3 f (.cycleX c) :=
    fun c => vDeg_eq_add_slack3 hb hdeg (.cycleX c) trivial
  have hy : ∀ c, 3 * vDeg f (.cycleY c) = n + vSlack3 f (.cycleY c) :=
    fun c => vDeg_eq_add_slack3 hb hdeg (.cycleY c) trivial
  have hdx := fun c => vDeg_cycleX_add f c
  have hdy := fun c => vDeg_cycleY_add f c
  have hnx := vNX_card f
  have hny := vNY_card f
  have hba := vBorderAll_card f
  have htot := vTotal_partition f
  unfold vColSlack3
  have hxR := hx .red; have hxB := hx .blue; have hxG := hx .green
  have hyR := hy .red; have hyB := hy .blue; have hyG := hy .green
  have hdxR := hdx .red; have hdxB := hdx .blue; have hdxG := hdx .green
  have hdyR := hdy .red; have hdyB := hdy .blue; have hdyG := hdy .green
  omega

lemma vDeg_border_eq {n i : ℕ} (f : Fin n → VegaVertex i)
    (v : VegaVertex i) (c : VegaColor) (hc : borderColor v = some c) :
    vDeg f v =
      (Finset.univ.filter (fun u => borderColor (f u) ≠ some c ∧ (borderColor (f u)).isSome ∧
        ((vegaFwdBool v (f u) || vegaFwdBool (f u) v) = true))).card +
      vSize f (.cycleX c) + vSize f (.cycleY c) := by
  set B := Finset.univ.filter (fun u => borderColor (f u) ≠ some c ∧ (borderColor (f u)).isSome ∧
    ((vegaFwdBool v (f u) || vegaFwdBool (f u) v) = true))
  have heq : Finset.univ.filter (fun u => (vegaFwdBool v (f u) || vegaFwdBool (f u) v) = true) =
      (B ∪ vClass f (.cycleX c)) ∪ vClass f (.cycleY c) := by
    ext u
    simp only [B, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hv : v <;> rw [hv] at hc <;> simp only [borderColor, Option.some.injEq, reduceCtorEq] at hc
    all_goals subst hc
    · cases hfu : f u <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
    · cases hfu : f u <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
    · cases hfu : f u <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
  have hd1 : Disjoint B (vClass f (.cycleX c)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [B, vClass, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2] at h1; simp [borderColor] at h1
  have hd2 : Disjoint (B ∪ vClass f (.cycleX c)) (vClass f (.cycleY c)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [B, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1
    · rw [h2] at h1; simp [borderColor] at h1
    · rw [h2] at h1; cases h1
  unfold vDeg vSize
  rw [heq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

lemma fact41_ii {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G)
    (v : VegaVertex i) (hv : VegaAllowed dY dR v) (c : VegaColor) (hc : borderColor v = some c) :
    3 * (Finset.univ.filter (fun u => borderColor (f u) ≠ some c ∧ (borderColor (f u)).isSome ∧
      ¬ ((vegaFwdBool v (f u) || vegaFwdBool (f u) v) = true))).card +
      vSlack3 f v + vColSlack3 f c = 3 * (vBorder f c).card := by
  set P := Finset.univ.filter (fun u => borderColor (f u) ≠ some c ∧ (borderColor (f u)).isSome ∧
    ((vegaFwdBool v (f u) || vegaFwdBool (f u) v) = true))
  set M := Finset.univ.filter (fun u => borderColor (f u) ≠ some c ∧ (borderColor (f u)).isSome ∧
    ¬ ((vegaFwdBool v (f u) || vegaFwdBool (f u) v) = true))
  have hPM : P.card + M.card + (vBorder f c).card = (vBorderAll f).card := by
    have hunion : (P ∪ M) ∪ vBorder f c = vBorderAll f := by
      ext u
      simp only [P, M, vBorder, vBorderAll, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hbc : borderColor (f u) = some c
      · simp [hbc]
      · by_cases his : (borderColor (f u)).isSome
        · simp only [hbc, his, ne_eq, not_false_eq_true, true_and, or_false, iff_true]; exact em _
        · simp [hbc, his]
    have hd1 : Disjoint P M := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [P, M, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2.2 h1.2.2
    have hd2 : Disjoint (P ∪ M) (vBorder f c) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [P, M, vBorder, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h1 | h1 <;> exact h1.1 h2
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hdv : vDeg f v = P.card + vSize f (.cycleX c) + vSize f (.cycleY c) := vDeg_border_eq f v c hc
  have hdx := vDeg_cycleX_add f c
  have hdy := vDeg_cycleY_add f c
  have hnx := vNX_card f
  have hny := vNY_card f
  have htot := vTotal_partition f
  have hsv := vDeg_eq_add_slack3 hb hdeg v hv
  have hsx := vDeg_eq_add_slack3 hb hdeg (.cycleX c) trivial
  have hsy := vDeg_eq_add_slack3 hb hdeg (.cycleY c) trivial
  unfold vColSlack3
  omega

lemma prop42_i {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G) :
    3 * (vBorderAll f).card ≤ n + 3 * (vSize f .apexX + vSize f .apexY) ∧
    (dY = false → 3 * (vBorderAll f).card ≤ n) := by
  have hnx_gt : n < 3 * (vNX f).card := by
    rw [← vDeg_apexX f]; exact vDeg_gt_third hb hdeg .apexX trivial
  have htot := vTotal_partition f
  constructor
  · have hxR := vDeg_gt_third hb hdeg (.cycleX .red) trivial
    have hxB := vDeg_gt_third hb hdeg (.cycleX .blue) trivial
    have hxG := vDeg_gt_third hb hdeg (.cycleX .green) trivial
    have hdxR := vDeg_cycleX_add f .red
    have hdxB := vDeg_cycleX_add f .blue
    have hdxG := vDeg_cycleX_add f .green
    have hny := vNY_card f
    have hba := vBorderAll_card f
    omega
  · intro hdY
    have hny_gt : n < 3 * (vNY f).card := by
      rw [← vDeg_apexY f]; exact vDeg_gt_third hb hdeg .apexY hdY
    omega

lemma prop42_ii_blue {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i)
    (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G) :
    3 * (vBorder f .green).card + vColSlack3 f .blue ≤ 3 * (vBorder f .blue).card ∧
    vSize f (.cycleX .green) ≤ vSize f (.cycleX .blue) ∧
    vSize f (.cycleY .green) ≤ vSize f (.cycleY .blue) := by
  have hmiss := fact41_ii hb hdeg (.blue ⟨i - 1, by omega⟩) trivial .blue rfl
  have hM_eq : Finset.univ.filter (fun u => borderColor (f u) ≠ some .blue ∧ (borderColor (f u)).isSome ∧
      ¬ ((vegaFwdBool (.blue ⟨i - 1, by omega⟩) (f u) || vegaFwdBool (f u) (.blue ⟨i - 1, by omega⟩)) = true)) =
      vBorder f .green := by
    ext u
    simp only [vBorder, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfu : f u with
    | red j =>
      simp [Bool.or_eq_true, vegaFwdBool_iff, borderColor, VegaForward]
      have := j.isLt; omega
    | blue _ => simp [borderColor]
    | green l =>
      simp [Bool.or_eq_true, vegaFwdBool_iff, borderColor, VegaForward]
      have := l.isLt; omega
    | _ => simp [borderColor]
  rw [hM_eq] at hmiss
  have hxb := vDeg_eq_add_slack3 hb hdeg (.cycleX .blue) trivial
  have hyb := vDeg_eq_add_slack3 hb hdeg (.cycleY .blue) trivial
  have hxg := vDeg_eq_add_slack3 hb hdeg (.cycleX .green) trivial
  have hyg := vDeg_eq_add_slack3 hb hdeg (.cycleY .green) trivial
  have hdxb := vDeg_cycleX_add f .blue
  have hdyb := vDeg_cycleY_add f .blue
  have hdxg := vDeg_cycleX_add f .green
  have hdyg := vDeg_cycleY_add f .green
  unfold vColSlack3 at hmiss ⊢
  refine ⟨by omega, by omega, by omega⟩

lemma prop42_ii_red {n i : ℕ} {G : SimpleGraph (Fin n)} {dY : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i)
    (hb : VegaBlowup G dY false f) (hdeg : OneThirdMinimumDegree G) :
    3 * (vBorder f .green).card + vColSlack3 f .red ≤ 3 * (vBorder f .red).card ∧
    vSize f (.cycleX .green) ≤ vSize f (.cycleX .red) ∧
    vSize f (.cycleY .green) ≤ vSize f (.cycleY .red) := by
  have hmiss := fact41_ii hb hdeg (.red ⟨0, by omega⟩) (Or.inl rfl) .red rfl
  have hM_eq : Finset.univ.filter (fun u => borderColor (f u) ≠ some .red ∧ (borderColor (f u)).isSome ∧
      ¬ ((vegaFwdBool (.red ⟨0, by omega⟩) (f u) || vegaFwdBool (f u) (.red ⟨0, by omega⟩)) = true)) =
      vBorder f .green := by
    ext u
    simp only [vBorder, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfu : f u with
    | red _ => simp [borderColor]
    | blue k =>
      simp [Bool.or_eq_true, vegaFwdBool_iff, borderColor, VegaForward]
    | green l =>
      simp [Bool.or_eq_true, vegaFwdBool_iff, borderColor, VegaForward]
    | _ => simp [borderColor]
  rw [hM_eq] at hmiss
  have hxr := vDeg_eq_add_slack3 hb hdeg (.cycleX .red) trivial
  have hyr := vDeg_eq_add_slack3 hb hdeg (.cycleY .red) trivial
  have hxg := vDeg_eq_add_slack3 hb hdeg (.cycleX .green) trivial
  have hyg := vDeg_eq_add_slack3 hb hdeg (.cycleY .green) trivial
  have hdxr := vDeg_cycleX_add f .red
  have hdyr := vDeg_cycleY_add f .red
  have hdxg := vDeg_cycleX_add f .green
  have hdyg := vDeg_cycleY_add f .green
  unfold vColSlack3 at hmiss ⊢
  refine ⟨by omega, by omega, by omega⟩

lemma prop43 {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i)
    (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G) :
    (i - 1) * (vSize f .apexX + vSize f .apexY) ≤ (vBorder f .red).card ∧
    (i - 1) * (vSize f .apexX + vSize f .apexY) ≤ (vBorder f .blue).card ∧
    (i - 1) * (vSize f .apexX + vSize f .apexY) ≤ (vBorder f .green).card := by
  have hstep : ∀ k : Fin (i - 1),
      vSize f .apexX + vSize f .apexY ≤ vSize f (.red ⟨k.val + 1, by omega⟩) ∧
      vSize f .apexX + vSize f .apexY ≤ vSize f (.green k) := by
    intro k
    have hklt := k.isLt
    have hrk := vDeg_gt_third hb hdeg (.red ⟨k.val + 1, by omega⟩) (Or.inr (by simp))
    have hbk1 := vDeg_gt_third hb hdeg (.blue ⟨k.val + 1, by omega⟩) trivial
    have hbk0 := vDeg_gt_third hb hdeg (.blue ⟨k.val, by omega⟩) trivial
    have hgk := vDeg_gt_third hb hdeg (.green k) trivial
    have hsum1 : vDeg f (.red ⟨k.val + 1, by omega⟩) + vDeg f (.blue ⟨k.val + 1, by omega⟩) +
        vDeg f (.green k) + vSize f .apexX + vSize f .apexY = n + vSize f (.red ⟨k.val + 1, by omega⟩) := by
      have h1 : ∀ u : Fin n,
          (if (vegaFwdBool (.red ⟨k.val + 1, by omega⟩) (f u) || vegaFwdBool (f u) (.red ⟨k.val + 1, by omega⟩)) = true then 1 else 0) +
          (if (vegaFwdBool (.blue ⟨k.val + 1, by omega⟩) (f u) || vegaFwdBool (f u) (.blue ⟨k.val + 1, by omega⟩)) = true then 1 else 0) +
          (if (vegaFwdBool (.green k) (f u) || vegaFwdBool (f u) (.green k)) = true then 1 else 0) +
          (if f u = .apexX then 1 else 0) + (if f u = .apexY then 1 else 0) =
          1 + (if f u = .red ⟨k.val + 1, by omega⟩ then 1 else 0) := by
        intro u
        cases hfu : f u with
        | red j =>
          simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, false_or, or_false, reduceCtorEq, ↓reduceIte, add_zero, VegaVertex.red.injEq]
          by_cases h1 : j.val ≤ k.val + 1 <;> by_cases h2 : k.val < j.val
          · have heq : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [h1, h2, heq]
          · have hne : j ≠ ⟨k.val + 1, by omega⟩ := fun h => h2 (by have := congrArg Fin.val h; simp at this; omega)
            simp [h1, h2, hne]
          · have hne : j ≠ ⟨k.val + 1, by omega⟩ := fun h => h1 (by have := congrArg Fin.val h; simp at this; omega)
            simp [h1, h2, hne]
          · omega
        | blue j =>
          simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, false_or, or_false, reduceCtorEq, ↓reduceIte, add_zero]
          by_cases h1 : k.val + 1 ≤ j.val <;> by_cases h2 : j.val ≤ k.val
          · omega
          · simp [h1, h2]
          · simp [h1, h2]
          · omega
        | green l =>
          simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, false_or, or_false, reduceCtorEq, ↓reduceIte, add_zero]
          by_cases h1 : l.val < k.val + 1 <;> by_cases h2 : k.val + 1 ≤ l.val
          · omega
          · simp [h1, h2]
          · simp [h1, h2]
          · omega
        | cycleX c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
        | cycleY c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
        | apexX => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
        | apexY => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
      have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun u _ => h1 u)
      simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at htot
      have hax : vSize f .apexX + vSize f .apexY ≤ n := by
        have := vNX_card f; have := vNY_card f; have := vTotal_partition f; omega
      change vDeg f (.red ⟨k.val + 1, by omega⟩) + vDeg f (.blue ⟨k.val + 1, by omega⟩) +
        vDeg f (.green k) + vSize f .apexX + vSize f .apexY =
        n + vSize f (.red ⟨k.val + 1, by omega⟩) at htot
      omega
    have hsum2 : vDeg f (.red ⟨k.val + 1, by omega⟩) + vDeg f (.blue ⟨k.val, by omega⟩) +
        vDeg f (.green k) + vSize f .apexX + vSize f .apexY = n + vSize f (.green k) := by
      have h2 : ∀ u : Fin n,
          (if (vegaFwdBool (.red ⟨k.val + 1, by omega⟩) (f u) || vegaFwdBool (f u) (.red ⟨k.val + 1, by omega⟩)) = true then 1 else 0) +
          (if (vegaFwdBool (.blue ⟨k.val, by omega⟩) (f u) || vegaFwdBool (f u) (.blue ⟨k.val, by omega⟩)) = true then 1 else 0) +
          (if (vegaFwdBool (.green k) (f u) || vegaFwdBool (f u) (.green k)) = true then 1 else 0) +
          (if f u = .apexX then 1 else 0) + (if f u = .apexY then 1 else 0) =
          1 + (if f u = .green k then 1 else 0) := by
        intro u
        cases hfu : f u with
        | red j =>
          simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, false_or, or_false, reduceCtorEq, ↓reduceIte, add_zero]
          by_cases h1 : j.val ≤ k.val <;> by_cases h2 : k.val < j.val
          · omega
          · simp [h1, h2]
          · simp [h1, h2]
          · omega
        | blue j =>
          simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, false_or, or_false, reduceCtorEq, ↓reduceIte, add_zero]
          by_cases h1 : k.val + 1 ≤ j.val <;> by_cases h2 : j.val ≤ k.val
          · omega
          · simp [h1, h2]
          · simp [h1, h2]
          · omega
        | green l =>
          simp only [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, false_or, or_false, reduceCtorEq, ↓reduceIte, add_zero, VegaVertex.green.injEq]
          by_cases h1 : l.val < k.val + 1 <;> by_cases h2 : k.val ≤ l.val
          · have heq : l = k := Fin.ext (by omega)
            simp [h1, h2, heq]
          · have hne : l ≠ k := fun h => h2 (by subst h; omega)
            simp [h1, h2, hne]
          · have hne : l ≠ k := fun h => h1 (by subst h; omega)
            simp [h1, h2, hne]
          · omega
        | cycleX c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
        | cycleY c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
        | apexX => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
        | apexY => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
      have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun u _ => h2 u)
      simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at htot
      have hax : vSize f .apexX + vSize f .apexY ≤ n := by
        have := vNX_card f; have := vNY_card f; have := vTotal_partition f; omega
      change vDeg f (.red ⟨k.val + 1, by omega⟩) + vDeg f (.blue ⟨k.val, by omega⟩) +
        vDeg f (.green k) + vSize f .apexX + vSize f .apexY =
        n + vSize f (.green k) at htot
      omega
    exact ⟨by omega, by omega⟩
  have hR : (i - 1) * (vSize f .apexX + vSize f .apexY) ≤ (vBorder f .red).card := by
    have hdisj : (↑(Finset.univ : Finset (Fin (i - 1))) : Set (Fin (i - 1))).PairwiseDisjoint
        (fun k => vClass f (.red ⟨k.val + 1, by omega⟩)) := by
      intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [vClass, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; injection h2 with h2; exact hne (Fin.ext (by have := congrArg Fin.val h2; simp at this; omega))
    have hsub : (Finset.univ : Finset (Fin (i - 1))).biUnion (fun k => vClass f (.red ⟨k.val + 1, by omega⟩)) ⊆
        vBorder f .red := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨k, _, hk⟩
      simp only [vClass, vBorder, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [hk]; rfl
    calc
      (i - 1) * (vSize f .apexX + vSize f .apexY)
          = ∑ _k : Fin (i - 1), (vSize f .apexX + vSize f .apexY) := by simp
      _ ≤ ∑ k : Fin (i - 1), vSize f (.red ⟨k.val + 1, by omega⟩) :=
          Finset.sum_le_sum (fun k _ => (hstep k).1)
      _ = ((Finset.univ : Finset (Fin (i - 1))).biUnion (fun k => vClass f (.red ⟨k.val + 1, by omega⟩))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (vBorder f .red).card := Finset.card_le_card hsub
  have hG : (i - 1) * (vSize f .apexX + vSize f .apexY) ≤ (vBorder f .green).card := by
    have hdisj : (↑(Finset.univ : Finset (Fin (i - 1))) : Set (Fin (i - 1))).PairwiseDisjoint
        (fun k => vClass f (.green k)) := by
      intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [vClass, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2; exact hne rfl
    have hsub : (Finset.univ : Finset (Fin (i - 1))).biUnion (fun k => vClass f (.green k)) ⊆
        vBorder f .green := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨k, _, hk⟩
      simp only [vClass, vBorder, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [hk]; rfl
    calc
      (i - 1) * (vSize f .apexX + vSize f .apexY)
          = ∑ _k : Fin (i - 1), (vSize f .apexX + vSize f .apexY) := by simp
      _ ≤ ∑ k : Fin (i - 1), vSize f (.green k) :=
          Finset.sum_le_sum (fun k _ => (hstep k).2)
      _ = ((Finset.univ : Finset (Fin (i - 1))).biUnion (fun k => vClass f (.green k))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (vBorder f .green).card := Finset.card_le_card hsub
  have hB : (i - 1) * (vSize f .apexX + vSize f .apexY) ≤ (vBorder f .blue).card := by
    have := (prop42_ii_blue hi hb hdeg).1
    omega
  exact ⟨hR, hB, hG⟩

-- Module 4: Prop 4.4, Prop 4.5, Corollary 4.6

open Classical

private lemma vegaColor_tri (t j k : VegaColor) (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    ∀ c : VegaColor, c = t ∨ c = j ∨ c = k := by
  intro c
  cases t <;> cases j <;> cases k <;>
    first | exact absurd rfl htj | exact absurd rfl htk | exact absurd rfl hjk | (cases c <;> simp)

private lemma vega_border_edge_no_common_nbr {i : ℕ} {u1 u2 w : VegaVertex i}
    {j k : VegaColor} (hbc1 : borderColor u1 = some j) (hbc2 : borderColor u2 = some k)
    (hadj12 : VegaForward u1 u2 ∨ VegaForward u2 u1)
    (h1 : VegaForward u1 w ∨ VegaForward w u1)
    (h2 : VegaForward u2 w ∨ VegaForward w u2) : False := by
  cases u1 <;> cases u2 <;> simp only [borderColor, reduceCtorEq] at hbc1 hbc2
  all_goals (
    cases w <;> simp only [VegaForward, or_false, false_or] at hadj12 h1 h2
    all_goals first | exact hadj12 | exact h1 | exact h2 | omega | (rw [h1] at h2; cases h2)
  )

private lemma vega_border_nbr_sub {i : ℕ} {v w : VegaVertex i} {c j k : VegaColor}
    (hbc : borderColor v = some c) (hc : c = j ∨ c = k)
    (hadj : VegaForward v w ∨ VegaForward w v) :
    (borderColor w).isSome = true ∨
      ((w = .cycleX j ∨ w = .cycleY k) ∨ (w = .cycleX k ∨ w = .cycleY j)) := by
  cases v <;> simp only [borderColor, Option.some.injEq, reduceCtorEq] at hbc
  all_goals (subst hbc; cases w <;> simp only [VegaForward, borderColor, Option.isSome_some, Option.isSome_none, or_false, false_or, reduceCtorEq] at hadj ⊢)
  all_goals (try exact Or.inl rfl)
  all_goals (try exact False.elim hadj)
  all_goals (rcases hc with rfl | rfl <;> simp [hadj])

private lemma vega_border_no_adj_C_apex {i : ℕ} {v w : VegaVertex i} {t j k : VegaColor}
    (htj : t ≠ j) (htk : t ≠ k)
    (hv : borderColor v = some t)
    (hw : ((w = .cycleX j ∨ w = .cycleY k) ∨ (w = .cycleX k ∨ w = .cycleY j)) ∨ (w = .apexX ∨ w = .apexY))
    (hadj : VegaForward v w ∨ VegaForward w v) : False := by
  cases v <;> simp only [borderColor, Option.some.injEq, reduceCtorEq] at hv
  all_goals (
    subst hv
    rcases hw with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
      simp only [VegaForward, or_false, false_or] at hadj
    all_goals first | exact hadj | exact htj hadj.symm | exact htk hadj.symm | exact htj hadj | exact htk hadj
  )

private lemma vega_border_indep_same {i : ℕ} {v w : VegaVertex i} {t : VegaColor}
    (hv : borderColor v = some t) (hw : borderColor w = some t)
    (hadj : VegaForward v w ∨ VegaForward w v) : False := by
  cases v <;> simp only [borderColor, Option.some.injEq, reduceCtorEq] at hv
  all_goals (
    subst hv
    cases w <;> simp only [borderColor, Option.some.injEq, reduceCtorEq] at hw
    all_goals simp [VegaForward] at hadj
  )

private lemma arith_bipartite_ordered (a b d e : ℕ) (h1 : b ≤ a) (h2 : d ≤ e) :
    8 * (a * d + b * e) ≤ (a + d + b + e) ^ 2 := by
  zify at h1 h2 ⊢
  nlinarith [sq_nonneg (2 * ((b : ℤ) - (d : ℤ)) + ((a : ℤ) - (b : ℤ)) - ((e : ℤ) - (d : ℤ)))]

private lemma arith_50_from_8_5_2 (E m n : ℕ) (h8 : 8 * E ≤ m ^ 2) (h5 : 5 * m ≤ 2 * n) :
    50 * E ≤ n ^ 2 := by
  nlinarith

private lemma arith_diff_sq_9 (a d b e Sjk x1 x2 : ℕ)
    (h1 : 3 * ((a + d : ℤ) - (b + e : ℤ)) = (x1 : ℤ) - (x2 : ℤ))
    (h2 : (Sjk : ℤ) = (x1 : ℤ) + (x2 : ℤ)) :
    ((a + d : ℤ) - (b + e : ℤ)) ^ 2 * 9 ≤ (Sjk : ℤ) ^ 2 := by
  nlinarith

private lemma arith_bipartite_unbal (a d b e Sjk : ℕ)
    (hdiff : ((a + d : ℤ) - (b + e : ℤ)) ^ 2 * 9 ≤ (Sjk : ℤ) ^ 2) :
    8 * (9 * (a * d + b * e)) ≤ 9 * (a + d + b + e) ^ 2 + Sjk ^ 2 := by
  zify at hdiff ⊢
  nlinarith [sq_nonneg ((a : ℤ) - (d : ℤ)), sq_nonneg ((b : ℤ) - (e : ℤ))]

private lemma arith_bipartite_unbal_shift (a d b e dx dy Sjk tot : ℕ)
    (hsum : (a + dy) + (d + dx) + (b + dy) + (e + dx) = tot)
    (hdiff : ((a + d : ℤ) - (b + e : ℤ)) ^ 2 * 9 ≤ (Sjk : ℤ) ^ 2) :
    72 * ((a + dy) * (d + dx) + (b + dy) * (e + dx)) ≤ 9 * tot ^ 2 + Sjk ^ 2 := by
  have hsumZ : (a : ℤ) + (dy : ℤ) + ((d : ℤ) + (dx : ℤ)) +
      ((b : ℤ) + (dy : ℤ)) + ((e : ℤ) + (dx : ℤ)) = (tot : ℤ) := by exact_mod_cast hsum
  zify at hdiff ⊢
  nlinarith [sq_nonneg (((a : ℤ) + (dy : ℤ)) - ((d : ℤ) + (dx : ℤ))),
    sq_nonneg (((b : ℤ) + (dy : ℤ)) - ((e : ℤ) + (dx : ℤ)))]

private lemma arith_50_from_72_48_19 (E m Sjk n : ℕ)
    (h72 : 72 * E ≤ 9 * m ^ 2 + Sjk ^ 2) (hm : 48 * m ≤ 19 * n) (hS : 6 * Sjk ≤ n) :
    50 * E ≤ n ^ 2 := by
  nlinarith

private lemma arith_50_from_72_18_7 (E tot Sjk n : ℕ)
    (h72 : 72 * E ≤ 9 * tot ^ 2 + Sjk ^ 2) (ht : 18 * tot ≤ 7 * n) (hS : 6 * Sjk ≤ n) :
    50 * E ≤ n ^ 2 := by
  nlinarith

private lemma vega_exists_border_edge {i : ℕ} (hi : 2 ≤ i) (dY dR : Bool)
    (j k : VegaColor) (hjk : j ≠ k) :
    ∃ u1 u2 : VegaVertex i, VegaAllowed dY dR u1 ∧ VegaAllowed dY dR u2 ∧
      borderColor u1 = some j ∧ borderColor u2 = some k ∧ (VegaForward u1 u2 ∨ VegaForward u2 u1) := by
  have hg0 : VegaAllowed dY dR (VegaVertex.green ⟨0, by omega⟩ : VegaVertex i) := trivial
  have hri : VegaAllowed dY dR (VegaVertex.red ⟨i - 1, by omega⟩ : VegaVertex i) := Or.inr (by simp; omega)
  have hb0 : VegaAllowed dY dR (VegaVertex.blue ⟨0, by omega⟩ : VegaVertex i) := trivial
  have hbi : VegaAllowed dY dR (VegaVertex.blue ⟨i - 1, by omega⟩ : VegaVertex i) := trivial
  cases j <;> cases k
  · exact absurd rfl hjk
  · exact ⟨.red ⟨i - 1, by omega⟩, .blue ⟨i - 1, by omega⟩, hri, hbi, rfl, rfl, Or.inl (by simp [VegaForward])⟩
  · exact ⟨.red ⟨i - 1, by omega⟩, .green ⟨0, by omega⟩, hri, hg0, rfl, rfl, Or.inr (by simp [VegaForward]; omega)⟩
  · exact ⟨.blue ⟨i - 1, by omega⟩, .red ⟨i - 1, by omega⟩, hbi, hri, rfl, rfl, Or.inr (by simp [VegaForward])⟩
  · exact absurd rfl hjk
  · exact ⟨.blue ⟨0, by omega⟩, .green ⟨0, by omega⟩, hb0, hg0, rfl, rfl, Or.inl (by simp [VegaForward])⟩
  · exact ⟨.green ⟨0, by omega⟩, .red ⟨i - 1, by omega⟩, hg0, hri, rfl, rfl, Or.inl (by simp [VegaForward]; omega)⟩
  · exact ⟨.green ⟨0, by omega⟩, .blue ⟨0, by omega⟩, hg0, hb0, rfl, rfl, Or.inr (by simp [VegaForward])⟩
  · exact absurd rfl hjk

private lemma vega_C_bipartite_cov {i : ℕ} {j k : VegaColor} (hjk : j ≠ k) {u w : VegaVertex i}
    (hu : (u = .cycleX j ∨ u = .cycleY k) ∨ (u = .cycleX k ∨ u = .cycleY j))
    (hw : (w = .cycleX j ∨ w = .cycleY k) ∨ (w = .cycleX k ∨ w = .cycleY j))
    (hadj : VegaForward u w ∨ VegaForward w u) :
    (u = .cycleX j ∧ w = .cycleY k) ∨
    (u = .cycleY k ∧ w = .cycleX j) ∨
    (u = .cycleX k ∧ w = .cycleY j) ∨
    (u = .cycleY j ∧ w = .cycleX k) := by
  rcases hu with (rfl | rfl) | (rfl | rfl) <;> rcases hw with (rfl | rfl) | (rfl | rfl) <;>
    simp only [VegaForward, or_false, false_or, ne_eq, not_true_eq_false] at hadj
  all_goals first
    | exact False.elim hadj
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private lemma vega_CD_bipartite_cov {i : ℕ} {j k : VegaColor} {u w : VegaVertex i}
    (hu : u = .cycleX j ∨ u = .cycleY k ∨ u = .cycleX k ∨ u = .cycleY j ∨ u = .apexX ∨ u = .apexY)
    (hw : w = .cycleX j ∨ w = .cycleY k ∨ w = .cycleX k ∨ w = .cycleY j ∨ w = .apexX ∨ w = .apexY)
    (hadj : VegaForward u w ∨ VegaForward w u) :
    ((u = .cycleX j ∨ u = .apexY) ∧ (w = .cycleY k ∨ w = .apexX)) ∨
    ((u = .cycleY k ∨ u = .apexX) ∧ (w = .cycleX j ∨ w = .apexY)) ∨
    ((u = .cycleX k ∨ u = .apexY) ∧ (w = .cycleY j ∨ w = .apexX)) ∨
    ((u = .cycleY j ∨ u = .apexX) ∧ (w = .cycleX k ∨ w = .apexY)) := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [VegaForward, or_false, false_or, ne_eq, not_true_eq_false] at hadj
  all_goals first
    | exact False.elim hadj
    | exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
    | exact Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
    | exact Or.inl ⟨Or.inr rfl, Or.inl rfl⟩
    | exact Or.inl ⟨Or.inr rfl, Or.inr rfl⟩
    | exact Or.inr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)
    | exact Or.inr (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩)
    | exact Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)
    | exact Or.inr (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩))

private lemma prop44_branch_le {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hb : VegaBlowup G dY dR f)
    (t j k : VegaColor) (hjk : j ≠ k)
    (hcond : (5 * (vColSlack3 f j + vColSlack3 f k) ≤ n ∧ n ≤ 10 * (vBorder f t).card ∧
        vSize f (.cycleX k) ≤ vSize f (.cycleX j) ∧ vSize f (.cycleY k) ≤ vSize f (.cycleY j)) ∨
      (6 * (vColSlack3 f j + vColSlack3 f k) ≤ n ∧ 5 * n ≤ 48 * (vBorder f t).card))
    (h42a : 3 * (vSize f (.cycleX j) + vSize f (.cycleY k)) + 3 * (vBorder f t).card +
        vSlack3 f (.cycleY j) + vSlack3 f (.cycleX k) = n)
    (h42b : 3 * (vSize f (.cycleX k) + vSize f (.cycleY j)) + 3 * (vBorder f t).card +
        vSlack3 f (.cycleY k) + vSlack3 f (.cycleX j) = n)
    (hC_card : ((vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))).card =
        vSize f (.cycleX j) + vSize f (.cycleY k) + vSize f (.cycleX k) + vSize f (.cycleY j))
    (hVt_le_half : (vBorder f t).card ≤ n / 2)
    (hvt_disj : Disjoint (vBorder f t)
        (((vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))) ∪
          (vClass f .apexX ∪ vClass f .apexY)))
    (h_edge_union : ∀ B : Finset (Fin n),
        B ⊆ ((vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))) ∪
          (vClass f .apexX ∪ vClass f .apexY) →
        vegaEdgeCount G (vBorder f t ∪ B) = vegaEdgeCount G B)
    (hmc : n / 2 - (vBorder f t).card ≤
        ((vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))).card) :
    HasSparseHalf G := by
  classical
  set a := vSize f (.cycleX j)
  set d := vSize f (.cycleY k)
  set b := vSize f (.cycleX k)
  set e := vSize f (.cycleY j)
  set Sjk := vColSlack3 f j + vColSlack3 f k
  set C : Finset (Fin n) :=
    (vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))
  set m := n / 2 - (vBorder f t).card
  obtain ⟨A, hAC, hAcard, hAavg⟩ := vegaEdgeCount_exists_subset_avg G C m hmc
  have hC_edges : vegaEdgeCount G C ≤ a * d + b * e := by
    have hcov : ∀ u ∈ C, ∀ w ∈ C, G.Adj u w →
        (u ∈ vClass f (.cycleX j) ∧ w ∈ vClass f (.cycleY k)) ∨
        (u ∈ vClass f (.cycleY k) ∧ w ∈ vClass f (.cycleX j)) ∨
        (u ∈ vClass f (.cycleX k) ∧ w ∈ vClass f (.cycleY j)) ∨
        (u ∈ vClass f (.cycleY j) ∧ w ∈ vClass f (.cycleX k)) := by
      intro u hu w hw hadj
      have hfw := ((hb.2.2 u w).mp hadj).2.2
      simp only [C, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw ⊢
      exact vega_C_bipartite_cov hjk hu hw hfw
    exact vegaEdgeCount_le_two_bipartite G C
      (vClass f (.cycleX j)) (vClass f (.cycleY k))
      (vClass f (.cycleX k)) (vClass f (.cycleY j)) hcov
  have hS_sub : A ⊆ C ∪ (vClass f .apexX ∪ vClass f .apexY) := Finset.Subset.trans hAC Finset.subset_union_left
  have hS_card : (vBorder f t ∪ A).card = n / 2 := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_right hS_sub hvt_disj), hAcard]; exact Nat.add_sub_of_le hVt_le_half
  have hS_edges : vegaEdgeCount G (vBorder f t ∪ A) = vegaEdgeCount G A := h_edge_union A hS_sub
  refine ⟨vBorder f t ∪ A, hS_card, ?_⟩
  change 50 * vegaEdgeCount G (vBorder f t ∪ A) ≤ n ^ 2
  rw [hS_edges]
  by_cases hC0 : C.card = 0
  · have hm0 : m = 0 := by omega
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA0
    have : vegaEdgeCount G ∅ = 0 := by have := vegaEdgeCount_eq_half_filter G ∅; simp at this; omega
    omega
  have hCpos : 0 < C.card := Nat.pos_of_ne_zero hC0
  rcases hcond with ⟨hSjk, hVt, hordX, hordY⟩ | ⟨hSjk, hVt⟩
  · have h8C : 8 * vegaEdgeCount G C ≤ C.card ^ 2 := by
      have h1 := arith_bipartite_ordered a b d e hordX hordY
      rw [hC_card]
      exact le_trans (Nat.mul_le_mul_left 8 hC_edges) h1
    have h8A : 8 * vegaEdgeCount G A ≤ m ^ 2 := by
      have hmul : C.card ^ 2 * (8 * vegaEdgeCount G A) ≤ C.card ^ 2 * m ^ 2 := by
        calc
          C.card ^ 2 * (8 * vegaEdgeCount G A) = 8 * (C.card ^ 2 * vegaEdgeCount G A) := by ring
          _ ≤ 8 * (m ^ 2 * vegaEdgeCount G C) := Nat.mul_le_mul_left 8 hAavg
          _ = m ^ 2 * (8 * vegaEdgeCount G C) := by ring
          _ ≤ m ^ 2 * C.card ^ 2 := Nat.mul_le_mul_left _ h8C
          _ = C.card ^ 2 * m ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hCpos)
    have hm_le : 5 * m ≤ 2 * n := by omega
    exact arith_50_from_8_5_2 (vegaEdgeCount G A) m n h8A hm_le
  · have h8C : 8 * (9 * vegaEdgeCount G C) ≤ 9 * C.card ^ 2 + Sjk ^ 2 := by
      have h1 : 3 * ((a + d : ℤ) - (b + e : ℤ)) =
          (((vSlack3 f (.cycleY k) + vSlack3 f (.cycleX j) : ℕ) : ℤ)) -
          (((vSlack3 f (.cycleY j) + vSlack3 f (.cycleX k) : ℕ) : ℤ)) := by
        zify at h42a h42b; push_cast; linarith only [h42a, h42b]
      have h2 : (Sjk : ℤ) =
          (((vSlack3 f (.cycleY k) + vSlack3 f (.cycleX j) : ℕ) : ℤ)) +
          (((vSlack3 f (.cycleY j) + vSlack3 f (.cycleX k) : ℕ) : ℤ)) := by
        unfold Sjk vColSlack3; push_cast; ring
      have hdiff := arith_diff_sq_9 a d b e Sjk _ _ h1 h2
      have hbu := arith_bipartite_unbal a d b e Sjk hdiff
      rw [hC_card]
      exact le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 9 hC_edges)) hbu
    have h8A : 72 * vegaEdgeCount G A ≤ 9 * m ^ 2 + Sjk ^ 2 := by
      have hmul : C.card ^ 2 * (72 * vegaEdgeCount G A) ≤ C.card ^ 2 * (9 * m ^ 2 + Sjk ^ 2) := by
        calc
          C.card ^ 2 * (72 * vegaEdgeCount G A) = 72 * (C.card ^ 2 * vegaEdgeCount G A) := by ring
          _ ≤ 72 * (m ^ 2 * vegaEdgeCount G C) := Nat.mul_le_mul_left 72 hAavg
          _ = m ^ 2 * (8 * (9 * vegaEdgeCount G C)) := by ring
          _ ≤ m ^ 2 * (9 * C.card ^ 2 + Sjk ^ 2) := Nat.mul_le_mul_left _ h8C
          _ = C.card ^ 2 * (9 * m ^ 2) + m ^ 2 * Sjk ^ 2 := by ring
          _ ≤ C.card ^ 2 * (9 * m ^ 2) + C.card ^ 2 * Sjk ^ 2 :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmc 2)) _
          _ = C.card ^ 2 * (9 * m ^ 2 + Sjk ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hCpos)
    have hm_le : 48 * m ≤ 19 * n := by omega
    exact arith_50_from_72_48_19 (vegaEdgeCount G A) m Sjk n h8A hm_le hSjk

private lemma prop44_branch_gt {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G)
    (t j k : VegaColor) (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k)
    (hcond : (5 * (vColSlack3 f j + vColSlack3 f k) ≤ n ∧ n ≤ 10 * (vBorder f t).card ∧
        vSize f (.cycleX k) ≤ vSize f (.cycleX j) ∧ vSize f (.cycleY k) ≤ vSize f (.cycleY j)) ∨
      (6 * (vColSlack3 f j + vColSlack3 f k) ≤ n ∧ 5 * n ≤ 48 * (vBorder f t).card))
    (h42a : 3 * (vSize f (.cycleX j) + vSize f (.cycleY k)) + 3 * (vBorder f t).card +
        vSlack3 f (.cycleY j) + vSlack3 f (.cycleX k) = n)
    (h42b : 3 * (vSize f (.cycleX k) + vSize f (.cycleY j)) + 3 * (vBorder f t).card +
        vSlack3 f (.cycleY k) + vSlack3 f (.cycleX j) = n)
    (hC_card : ((vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))).card =
        vSize f (.cycleX j) + vSize f (.cycleY k) + vSize f (.cycleX k) + vSize f (.cycleY j))
    (h43 : 3 * ((vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))).card +
        6 * (vBorder f t).card + (vColSlack3 f j + vColSlack3 f k) = 2 * n)
    (h44 : 6 * (vBorder f t).card + (vColSlack3 f j + vColSlack3 f k) ≤ 3 * (vBorderAll f).card)
    (hVt_le_half : (vBorder f t).card ≤ n / 2)
    (hvt_disj : Disjoint (vBorder f t)
        (((vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))) ∪
          (vClass f .apexX ∪ vClass f .apexY)))
    (h_edge_union : ∀ B : Finset (Fin n),
        B ⊆ ((vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))) ∪
          (vClass f .apexX ∪ vClass f .apexY) →
        vegaEdgeCount G (vBorder f t ∪ B) = vegaEdgeCount G B)
    (hmc : ¬ (n / 2 - (vBorder f t).card ≤
        ((vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))).card)) :
    HasSparseHalf G := by
  classical
  set a := vSize f (.cycleX j)
  set d := vSize f (.cycleY k)
  set b := vSize f (.cycleX k)
  set e := vSize f (.cycleY j)
  set Sjk := vColSlack3 f j + vColSlack3 f k
  set C : Finset (Fin n) :=
    (vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))
  set m := n / 2 - (vBorder f t).card
  have hcm : C.card < m := Nat.lt_of_not_ge hmc
  have hxy_disj : Disjoint (vClass f .apexX) (vClass f .apexY) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp [vClass] at h1 h2; rw [h1] at h2; cases h2
  have hC_xy_disj : Disjoint C (vClass f .apexX ∪ vClass f .apexY) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [C, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (h1 | h1) | (h1 | h1) <;> rcases h2 with h2 | h2 <;> (rw [h1] at h2; cases h2)
  have havail : m - C.card ≤ (vClass f .apexX ∪ vClass f .apexY).card := by
    have h41 := fact41_i hb hdeg
    have hp42 := (prop42_i hb hdeg).1
    have hS_sum : vColSlack3 f t + Sjk = 3 * (vSize f .apexX + vSize f .apexY) := by
      unfold Sjk
      cases t <;> cases j <;> cases k <;>
        first | exact absurd rfl htj | exact absurd rfl htk | exact absurd rfl hjk | omega
    rw [Finset.card_union_of_disjoint hxy_disj]
    change m - C.card ≤ vSize f .apexX + vSize f .apexY
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq havail
  set Dx := D ∩ vClass f .apexX
  set Dy := D ∩ vClass f .apexY
  have hD_split : Dx.card + Dy.card = m - C.card := by
    have hunion : Dx ∪ Dy = D := by
      ext u
      simp only [Dx, Dy, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu; rcases Finset.mem_union.mp (hDsub hu) with hx | hy
        · exact Or.inl ⟨hu, hx⟩
        · exact Or.inr ⟨hu, hy⟩
    have hd : Disjoint Dx Dy := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hxy_disj
    rw [← Finset.card_union_of_disjoint hd, hunion, hDcard]
  have hCD_edges : vegaEdgeCount G (C ∪ D) ≤ (a + Dy.card) * (d + Dx.card) + (b + Dy.card) * (e + Dx.card) := by
    have hcov : ∀ u ∈ C ∪ D, ∀ w ∈ C ∪ D, G.Adj u w →
        (u ∈ vClass f (.cycleX j) ∪ Dy ∧ w ∈ vClass f (.cycleY k) ∪ Dx) ∨
        (u ∈ vClass f (.cycleY k) ∪ Dx ∧ w ∈ vClass f (.cycleX j) ∪ Dy) ∨
        (u ∈ vClass f (.cycleX k) ∪ Dy ∧ w ∈ vClass f (.cycleY j) ∪ Dx) ∨
        (u ∈ vClass f (.cycleY j) ∪ Dx ∧ w ∈ vClass f (.cycleX k) ∪ Dy) := by
      intro u hu w hw hadj
      have hfw := ((hb.2.2 u w).mp hadj).2.2
      have hmem_v : ∀ z ∈ C ∪ D,
          f z = .cycleX j ∨ f z = .cycleY k ∨ f z = .cycleX k ∨ f z = .cycleY j ∨ f z = .apexX ∨ f z = .apexY := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzC | hzD
        · simp only [C, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
          rcases hzC with (h | h) | (h | h) <;> simp [h]
        · have hD := hDsub hzD
          simp only [vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hD
          rcases hD with h | h <;> simp [h]
      have hres := vega_CD_bipartite_cov (hmem_v u hu) (hmem_v w hw) hfw
      have hmem_side : ∀ z ∈ C ∪ D, ∀ c : VegaColor,
          (f z = .cycleX c ∨ f z = .apexY) → z ∈ vClass f (.cycleX c) ∪ Dy := by
        intro z hz c hfz
        rcases hfz with h1 | h2
        · exact Finset.mem_union_left _ (by simp [vClass, h1])
        · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, by simp [vClass, h2]⟩)
          rcases Finset.mem_union.mp hz with hzC | hzD
          · simp only [C, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
            rcases hzC with (h | h) | (h | h) <;> rw [h2] at h <;> cases h
          · exact hzD
      have hmem_sideY : ∀ z ∈ C ∪ D, ∀ c : VegaColor,
          (f z = .cycleY c ∨ f z = .apexX) → z ∈ vClass f (.cycleY c) ∪ Dx := by
        intro z hz c hfz
        rcases hfz with h1 | h2
        · exact Finset.mem_union_left _ (by simp [vClass, h1])
        · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, by simp [vClass, h2]⟩)
          rcases Finset.mem_union.mp hz with hzC | hzD
          · simp only [C, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
            rcases hzC with (h | h) | (h | h) <;> rw [h2] at h <;> cases h
          · exact hzD
      rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hmem_side u hu j h1, hmem_sideY w hw k h2⟩
      · exact Or.inr (Or.inl ⟨hmem_sideY u hu k h1, hmem_side w hw j h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hmem_side u hu k h1, hmem_sideY w hw j h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hmem_sideY u hu j h1, hmem_side w hw k h2⟩))
    have hle := vegaEdgeCount_le_two_bipartite G (C ∪ D)
      (vClass f (.cycleX j) ∪ Dy) (vClass f (.cycleY k) ∪ Dx)
      (vClass f (.cycleX k) ∪ Dy) (vClass f (.cycleY j) ∪ Dx) hcov
    have hc1 : (vClass f (.cycleX j) ∪ Dy).card ≤ a + Dy.card := Finset.card_union_le _ _
    have hc2 : (vClass f (.cycleY k) ∪ Dx).card ≤ d + Dx.card := Finset.card_union_le _ _
    have hc3 : (vClass f (.cycleX k) ∪ Dy).card ≤ b + Dy.card := Finset.card_union_le _ _
    have hc4 : (vClass f (.cycleY j) ∪ Dx).card ≤ e + Dx.card := Finset.card_union_le _ _
    exact le_trans hle (Nat.add_le_add (Nat.mul_le_mul hc1 hc2) (Nat.mul_le_mul hc3 hc4))
  have hCD_sub : C ∪ D ⊆ C ∪ (vClass f .apexX ∪ vClass f .apexY) :=
    Finset.union_subset Finset.subset_union_left (Finset.Subset.trans hDsub Finset.subset_union_right)
  have hS_card : (vBorder f t ∪ (C ∪ D)).card = n / 2 := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_right hCD_sub hvt_disj),
        Finset.card_union_of_disjoint (Disjoint.mono_right hDsub hC_xy_disj), hDcard,
        Nat.add_sub_of_le (le_of_lt hcm)]
    exact Nat.add_sub_of_le hVt_le_half
  refine ⟨vBorder f t ∪ (C ∪ D), hS_card, ?_⟩
  change 50 * vegaEdgeCount G (vBorder f t ∪ (C ∪ D)) ≤ n ^ 2
  rw [h_edge_union (C ∪ D) hCD_sub]
  have h2mc : 3 * (2 * m - C.card) ≤ n + Sjk := by omega
  rcases hcond with ⟨hSjk, _, hordX, hordY⟩ | ⟨hSjk, _⟩
  · have h8 : 8 * vegaEdgeCount G (C ∪ D) ≤ (2 * m - C.card) ^ 2 := by
      have hsum : (a + Dy.card) + (d + Dx.card) + (b + Dy.card) + (e + Dx.card) = 2 * m - C.card := by omega
      have h1 := arith_bipartite_ordered (a + Dy.card) (b + Dy.card) (d + Dx.card) (e + Dx.card) (by omega) (by omega)
      rw [hsum] at h1
      omega
    have h5 : 5 * (2 * m - C.card) ≤ 2 * n := by omega
    exact arith_50_from_8_5_2 (vegaEdgeCount G (C ∪ D)) (2 * m - C.card) n h8 h5
  · have h8 : 72 * vegaEdgeCount G (C ∪ D) ≤ 9 * (2 * m - C.card) ^ 2 + Sjk ^ 2 := by
      have hsum : (a + Dy.card) + (d + Dx.card) + (b + Dy.card) + (e + Dx.card) = 2 * m - C.card := by omega
      have h1 : 3 * ((a + d : ℤ) - (b + e : ℤ)) =
          (((vSlack3 f (.cycleY k) + vSlack3 f (.cycleX j) : ℕ) : ℤ)) -
          (((vSlack3 f (.cycleY j) + vSlack3 f (.cycleX k) : ℕ) : ℤ)) := by
        zify at h42a h42b; push_cast; linarith only [h42a, h42b]
      have h2 : (Sjk : ℤ) =
          (((vSlack3 f (.cycleY k) + vSlack3 f (.cycleX j) : ℕ) : ℤ)) +
          (((vSlack3 f (.cycleY j) + vSlack3 f (.cycleX k) : ℕ) : ℤ)) := by
        unfold Sjk vColSlack3; push_cast; ring
      have hdiff := arith_diff_sq_9 a d b e Sjk _ _ h1 h2
      have hbu := arith_bipartite_unbal_shift a d b e Dx.card Dy.card Sjk (2 * m - C.card) hsum hdiff
      exact le_trans (Nat.mul_le_mul_left 72 hCD_edges) hbu
    have h6 : 18 * (2 * m - C.card) ≤ 7 * n := by omega
    exact arith_50_from_72_18_7 (vegaEdgeCount G (C ∪ D)) (2 * m - C.card) Sjk n h8 h6 hSjk
  

lemma prop44_core {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i)
    (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G)
    (t j k : VegaColor) (htj : t ≠ j) (htk : t ≠ k) (hjk : j ≠ k) :
    ((5 * (vColSlack3 f j + vColSlack3 f k) ≤ n ∧ n ≤ 10 * (vBorder f t).card ∧
        vSize f (.cycleX k) ≤ vSize f (.cycleX j) ∧ vSize f (.cycleY k) ≤ vSize f (.cycleY j)) ∨
      (6 * (vColSlack3 f j + vColSlack3 f k) ≤ n ∧ 5 * n ≤ 48 * (vBorder f t).card)) →
    HasSparseHalf G := by
  classical
  intro hcond
  have hcolors : ∀ c : VegaColor, c = t ∨ c = j ∨ c = k := vegaColor_tri t j k htj htk hjk
  have hxj := vDeg_eq_add_slack3 hb hdeg (.cycleX j) trivial
  have hyj := vDeg_eq_add_slack3 hb hdeg (.cycleY j) trivial
  have hxk := vDeg_eq_add_slack3 hb hdeg (.cycleX k) trivial
  have hyk := vDeg_eq_add_slack3 hb hdeg (.cycleY k) trivial
  have hdxj := vDeg_cycleX_add f j
  have hdxk := vDeg_cycleX_add f k
  have hdyj := vDeg_cycleY_add f j
  have hdyk := vDeg_cycleY_add f k
  have hba := vBorderAll_card f
  have hnx := vNX_card f
  have hny := vNY_card f
  have htot := vTotal_partition f
  have hsum_b : (vBorder f t).card + (vBorder f j).card + (vBorder f k).card = (vBorderAll f).card := by
    cases t <;> cases j <;> cases k <;>
      first | exact absurd rfl htj | exact absurd rfl htk | exact absurd rfl hjk | omega
  have hsum_x : vSize f (.cycleX t) + vSize f (.cycleX j) + vSize f (.cycleX k) + vSize f .apexY = (vNX f).card := by
    cases t <;> cases j <;> cases k <;>
      first | exact absurd rfl htj | exact absurd rfl htk | exact absurd rfl hjk | omega
  have hsum_y : vSize f (.cycleY t) + vSize f (.cycleY j) + vSize f (.cycleY k) + vSize f .apexX = (vNY f).card := by
    cases t <;> cases j <;> cases k <;>
      first | exact absurd rfl htj | exact absurd rfl htk | exact absurd rfl hjk | omega
  set a := vSize f (.cycleX j)
  set d := vSize f (.cycleY k)
  set b := vSize f (.cycleX k)
  set e := vSize f (.cycleY j)
  set Sjk := vColSlack3 f j + vColSlack3 f k
  have h42a : 3 * (a + d) + 3 * (vBorder f t).card + vSlack3 f (.cycleY j) + vSlack3 f (.cycleX k) = n := by
    linarith only [hyj, hxk, hdyj, hdxk, hsum_b, htot, hsum_x, hsum_y]
  have h42b : 3 * (b + e) + 3 * (vBorder f t).card + vSlack3 f (.cycleY k) + vSlack3 f (.cycleX j) = n := by
    linarith only [hyk, hxj, hdyk, hdxj, hsum_b, htot, hsum_x, hsum_y]
  set C : Finset (Fin n) :=
    (vClass f (.cycleX j) ∪ vClass f (.cycleY k)) ∪ (vClass f (.cycleX k) ∪ vClass f (.cycleY j))
  have hC_card : C.card = a + d + b + e := by
    have hd1 : Disjoint (vClass f (.cycleX j)) (vClass f (.cycleY k)) := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp [vClass] at h1 h2; rw [h1] at h2; cases h2
    have hd2 : Disjoint (vClass f (.cycleX k)) (vClass f (.cycleY j)) := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp [vClass] at h1 h2; rw [h1] at h2; cases h2
    have hd3 : Disjoint (vClass f (.cycleX j) ∪ vClass f (.cycleY k))
        (vClass f (.cycleX k) ∪ vClass f (.cycleY j)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> simp [hjk, hjk.symm] at h2
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    simp only [a, d, b, e, vSize]; ring
  have h43 : 3 * C.card + 6 * (vBorder f t).card + Sjk = 2 * n := by
    unfold Sjk vColSlack3; linarith only [hC_card, h42a, h42b]
  have h44 : 6 * (vBorder f t).card + Sjk ≤ 3 * (vBorderAll f).card := by
    have hedge := vega_exists_border_edge hi dY dR j k hjk
    rcases hedge with ⟨u1, u2, hu1, hu2, hbc1, hbc2, hadj12⟩
    have hd1 := vDeg_gt_third hb hdeg u1 hu1
    have hd2 := vDeg_gt_third hb hdeg u2 hu2
    have hdisj_deg : vDeg f u1 + vDeg f u2 ≤ (vBorderAll f).card + C.card := by
      set N1 := Finset.univ.filter (fun w => (vegaFwdBool u1 (f w) || vegaFwdBool (f w) u1) = true)
      set N2 := Finset.univ.filter (fun w => (vegaFwdBool u2 (f w) || vegaFwdBool (f w) u2) = true)
      have hdisj : Disjoint N1 N2 := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [N1, N2, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, vegaFwdBool_iff] at h1 h2
        exact vega_border_edge_no_common_nbr hbc1 hbc2 hadj12 h1 h2
      have hsub : N1 ∪ N2 ⊆ vBorderAll f ∪ C := by
        intro w hw
        simp only [N1, N2, vBorderAll, C, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.or_eq_true, vegaFwdBool_iff] at hw ⊢
        rcases hw with hw | hw
        · exact vega_border_nbr_sub hbc1 (Or.inl rfl) hw
        · exact vega_border_nbr_sub hbc2 (Or.inr rfl) hw
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hle
      change N1.card + N2.card ≤ (vBorderAll f).card + C.card
      exact le_trans hle (Finset.card_union_le _ _)
    omega
  have hVt_le_half : (vBorder f t).card ≤ n / 2 := by omega
  set m := n / 2 - (vBorder f t).card
  have hvt_no_adj : ∀ u ∈ vBorder f t, ∀ w ∈ C ∪ (vClass f .apexX ∪ vClass f .apexY), ¬ G.Adj u w := by
    intro u hu w hw hadj
    have hfw := ((hb.2.2 u w).mp hadj).2.2
    simp only [vBorder, C, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    exact vega_border_no_adj_C_apex htj htk hu hw hfw
  have hvt_indep : ∀ u ∈ vBorder f t, ∀ w ∈ vBorder f t, ¬ G.Adj u w := by
    intro u hu w hw hadj
    have hfw := ((hb.2.2 u w).mp hadj).2.2
    simp only [vBorder, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    exact vega_border_indep_same hu hw hfw
  have hvt_disj : Disjoint (vBorder f t) (C ∪ (vClass f .apexX ∪ vClass f .apexY)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [vBorder, C, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ((h2 | h2) | (h2 | h2)) | (h2 | h2) <;> (rw [h2] at h1; simp [borderColor] at h1)
  have h_edge_union : ∀ B : Finset (Fin n), B ⊆ C ∪ (vClass f .apexX ∪ vClass f .apexY) →
      vegaEdgeCount G (vBorder f t ∪ B) = vegaEdgeCount G B := by
    intro B hB
    have h2S := vegaEdgeCount_eq_half_filter G (vBorder f t ∪ B)
    have h2B := vegaEdgeCount_eq_half_filter G B
    have hsum : ∑ u ∈ vBorder f t ∪ B, ((vBorder f t ∪ B).filter (fun w => G.Adj u w)).card =
        ∑ u ∈ B, (B.filter (fun w => G.Adj u w)).card := by
      have hdisj : Disjoint (vBorder f t) B := Disjoint.mono_right hB hvt_disj
      rw [Finset.sum_union hdisj]
      have hzero : ∑ u ∈ vBorder f t, ((vBorder f t ∪ B).filter (fun w => G.Adj u w)).card = 0 := by
        apply Finset.sum_eq_zero; intro u hu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hadj
        rcases Finset.mem_union.mp hw with hw | hw
        · exact hvt_indep u hu w hw hadj
        · exact hvt_no_adj u hu w (hB hw) hadj
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hw | hw, hadj⟩
        · exact absurd hadj.symm (hvt_no_adj w hw u (hB hu))
        · exact ⟨hw, hadj⟩
      · rintro ⟨hw, hadj⟩; exact ⟨Or.inr hw, hadj⟩
    omega
  by_cases hmc : m ≤ C.card
  · exact prop44_branch_le hb t j k hjk hcond h42a h42b hC_card hVt_le_half hvt_disj h_edge_union hmc
  · exact prop44_branch_gt hb hdeg t j k htj htk hjk hcond h42a h42b hC_card h43 h44 hVt_le_half hvt_disj h_edge_union hmc

private def vegaBorderPos {i : ℕ} : VegaVertex i → ℕ
  | .red j => j.val
  | .blue k => i + k.val
  | .green l => 2 * i + l.val
  | _ => 0

lemma prop45_side {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i)
    (hb : VegaBlowup G dY dR f)
    (I : Finset (Fin n)) (hI_indep : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w)
    (hI_disj : Disjoint I (vBorderAll f))
    (hI_ge : n - (vBorderAll f).card ≤ 2 * I.card)
    (hcross : I.card < n / 2 → ∀ u ∈ vBorderAll f, 48 * (I.filter (fun w => G.Adj u w)).card + 48 * (n / 2 - I.card) ≤ 13 * n) :
    HasSparseHalf G := by
  classical
  by_cases hIhalf : n / 2 ≤ I.card
  · obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hIhalf
    refine ⟨S, hScard, ?_⟩
    change 50 * vegaEdgeCount G S ≤ n ^ 2
    have h0 : vegaEdgeCount G S = 0 := by
      have h2 := vegaEdgeCount_eq_half_filter G S
      have hsum : ∑ u ∈ S, (S.filter (fun w => G.Adj u w)).card = 0 := by
        apply Finset.sum_eq_zero; intro u hu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw; exact hI_indep u (hSI hu) w (hSI hw)
      omega
    omega
  · set m := n / 2 - I.card
    have h2m_le : 2 * m ≤ (vBorderAll f).card := by omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq h2m_le
    have hpos_lt : ∀ u ∈ W, vegaBorderPos (f u) < 3 * i - 1 := by
      intro u hu
      have hbu := hWsub hu
      simp only [vBorderAll, Finset.mem_filter, Finset.mem_univ, true_and] at hbu
      cases hfu : f u with
      | red j => simp [vegaBorderPos]; have := j.isLt; omega
      | blue k => simp [vegaBorderPos]; have := k.isLt; omega
      | green l => simp [vegaBorderPos]; have := l.isLt; omega
      | _ => rw [hfu] at hbu; simp [borderColor] at hbu
    have hadj_and : ∀ u ∈ W, ∀ v ∈ W, G.Adj u v →
        i ≤ (vegaBorderPos (f v) + (3 * i - 1) - vegaBorderPos (f u)) % (3 * i - 1) ∧
        (vegaBorderPos (f v) + (3 * i - 1) - vegaBorderPos (f u)) % (3 * i - 1) ≤ 2 * i - 1 := by
      intro u hu v hv hadj
      have hfw := (hb.2.2 u v).mp hadj
      have hbu := hWsub hu
      have hbv := hWsub hv
      simp only [vBorderAll, Finset.mem_filter, Finset.mem_univ, true_and] at hbu hbv
      cases hfu : f u <;> cases hfv : f v <;> rw [hfu] at hbu hfw <;> rw [hfv] at hbv hfw <;>
        simp [borderColor, VegaAdj, VegaForward, vegaBorderPos] at hbu hbv hfw ⊢
      · rename_i j k
        have hj := j.isLt; have hk := k.isLt
        have heq : i + k.val + (3 * i - 1) - j.val = (i + k.val - j.val) + (3 * i - 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rename_i j l
        have hj := j.isLt; have hl := l.isLt
        have heq : 2 * i + l.val + (3 * i - 1) - j.val = (2 * i + l.val - j.val) + (3 * i - 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rename_i k j
        have hj := j.isLt; have hk := k.isLt
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rename_i k l
        have hk := k.isLt; have hl := l.isLt
        have heq : 2 * i + l.val + (3 * i - 1) - (i + k.val) = (i + l.val - k.val) + (3 * i - 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rename_i l j
        have hj := j.isLt; have hl := l.isLt
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rename_i l k
        have hk := k.isLt; have hl := l.isLt
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨Q, hQW, hQcard, hQedges⟩ := andrasfai_sparse_half G hi W hWcard (fun u => vegaBorderPos (f u)) hpos_lt hadj_and
    have hQsub : Q ⊆ vBorderAll f := Finset.Subset.trans hQW hWsub
    have hIQ_disj : Disjoint I Q := Disjoint.mono_right hQsub hI_disj
    have hScard : (I ∪ Q).card = n / 2 := by
      rw [Finset.card_union_of_disjoint hIQ_disj, hQcard]; omega
    have hSedges : vegaEdgeCount G (I ∪ Q) =
        vegaEdgeCount G Q + ∑ u ∈ Q, (I.filter (fun w => G.Adj u w)).card := by
      have h2S := vegaEdgeCount_eq_half_filter G (I ∪ Q)
      have h2Q := vegaEdgeCount_eq_half_filter G Q
      have hsplit : ∑ u ∈ I ∪ Q, ((I ∪ Q).filter (fun w => G.Adj u w)).card =
          (∑ u ∈ I, (Q.filter (fun w => G.Adj u w)).card) +
          (∑ u ∈ Q, (I.filter (fun w => G.Adj u w)).card) +
          (∑ u ∈ Q, (Q.filter (fun w => G.Adj u w)).card) := by
        rw [Finset.sum_union hIQ_disj]
        have hIpart : ∑ u ∈ I, ((I ∪ Q).filter (fun w => G.Adj u w)).card =
            ∑ u ∈ I, (Q.filter (fun w => G.Adj u w)).card := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hw | hw, hadj⟩
            · exact absurd hadj (hI_indep u hu w hw)
            · exact ⟨hw, hadj⟩
          · rintro ⟨hw, hadj⟩; exact ⟨Or.inr hw, hadj⟩
        have hQpart : ∑ u ∈ Q, ((I ∪ Q).filter (fun w => G.Adj u w)).card =
            (∑ u ∈ Q, (I.filter (fun w => G.Adj u w)).card) +
            (∑ u ∈ Q, (Q.filter (fun w => G.Adj u w)).card) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.filter_union, Finset.card_union_of_disjoint
            (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hIQ_disj)]
        rw [hIpart, hQpart, add_assoc]
      have hsym : ∑ u ∈ I, (Q.filter (fun w => G.Adj u w)).card =
          ∑ u ∈ Q, (I.filter (fun w => G.Adj u w)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => ?_))
        by_cases h : G.Adj w u
        · simp [h, h.symm]
        · have h' : ¬ G.Adj u w := fun h2 => h h2.symm
          simp [h, h']
      omega
    have hsum_cross : 48 * (∑ u ∈ Q, (I.filter (fun w => G.Adj u w)).card) + 48 * (m * m) ≤ 13 * n * m := by
      have h1 : ∑ u ∈ Q, (48 * (I.filter (fun w => G.Adj u w)).card + 48 * m) ≤ ∑ _u ∈ Q, (13 * n) :=
        Finset.sum_le_sum (fun u hu => hcross (Nat.lt_of_not_ge hIhalf) u (hQsub hu))
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hQcard, smul_eq_mul] at h1
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h1
    refine ⟨I ∪ Q, hScard, ?_⟩
    change 50 * vegaEdgeCount G (I ∪ Q) ≤ n ^ 2
    rw [hSedges]
    zify at hQedges hsum_cross ⊢
    nlinarith only [hQedges, hsum_cross, sq_nonneg (2208 * (m : ℤ) - 325 * (n : ℤ))]

lemma prop45 {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i)
    (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G)
    (hsmall : ∀ c : VegaColor, 48 * (vBorder f c).card ≤ 5 * n) :
    HasSparseHalf G := by
  have htot := vTotal_partition f
  by_cases hxy : (vNY f).card ≤ (vNX f).card
  · refine prop45_side hi hb (vNX f) ?_ ?_ (by omega) ?_
    · intro u hu w hw hadj
      have hfw := (hb.2.2 u w).mp hadj
      simp only [vNX, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
      cases hfu : f u <;> cases hfw' : f w <;> rw [hfu] at hu hfw <;> rw [hfw'] at hw hfw <;>
        simp [VegaAdj, VegaForward, isNX, isNY] at hu hw hfw
    · rw [Finset.disjoint_left]; intro u h1 h2
      simp only [vNX, vBorderAll, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hfu : f u <;> rw [hfu] at h1 h2 <;> simp [borderColor, isNX, isNY] at h1 h2
    · intro hIlt u hu
      simp only [vBorderAll, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hbc : ∃ c, borderColor (f u) = some c := Option.isSome_iff_exists.mp hu
      rcases hbc with ⟨c, hc⟩
      have hfil : (vNX f).filter (fun w => G.Adj u w) = vClass f (.cycleX c) := by
        ext w
        simp only [vNX, vClass, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hb.2.2 u w]
        have huA := hb.1 u; have hwA := hb.1 w
        cases hfu : f u <;> rw [hfu] at hc <;> simp only [borderColor, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
        all_goals (
          cases hfw : f w <;> simp [VegaAdj, VegaForward, isNX, isNY, huA, hwA]
          all_goals (constructor <;> intro h <;> simp_all)
        )
      rw [hfil]
      have hyc := vDeg_gt_third hb hdeg (.cycleY c) trivial
      have hadd := vDeg_cycleY_add f c
      have hsm := hsmall c
      have hnx := vNX_card f
      have hle : vSize f (.cycleX c) ≤ (vNX f).card := by cases c <;> omega
      change 48 * vSize f (.cycleX c) + 48 * (n / 2 - (vNX f).card) ≤ 13 * n
      omega
  · refine prop45_side hi hb (vNY f) ?_ ?_ (by omega) ?_
    · intro u hu w hw hadj
      have hfw := (hb.2.2 u w).mp hadj
      simp only [vNY, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
      cases hfu : f u <;> cases hfw' : f w <;> rw [hfu] at hu hfw <;> rw [hfw'] at hw hfw <;>
        simp [VegaAdj, VegaForward, isNX, isNY] at hu hw hfw
    · rw [Finset.disjoint_left]; intro u h1 h2
      simp only [vNY, vBorderAll, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases hfu : f u <;> rw [hfu] at h1 h2 <;> simp [borderColor, isNX, isNY] at h1 h2
    · intro hIlt u hu
      simp only [vBorderAll, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hbc : ∃ c, borderColor (f u) = some c := Option.isSome_iff_exists.mp hu
      rcases hbc with ⟨c, hc⟩
      have hfil : (vNY f).filter (fun w => G.Adj u w) = vClass f (.cycleY c) := by
        ext w
        simp only [vNY, vClass, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hb.2.2 u w]
        have huA := hb.1 u; have hwA := hb.1 w
        cases hfu : f u <;> rw [hfu] at hc <;> simp only [borderColor, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
        all_goals (
          cases hfw : f w <;> simp [VegaAdj, VegaForward, isNX, isNY, huA, hwA]
          all_goals (constructor <;> intro h <;> simp_all)
        )
      rw [hfil]
      have hxc := vDeg_gt_third hb hdeg (.cycleX c) trivial
      have hadd := vDeg_cycleX_add f c
      have hsm := hsmall c
      have hny := vNY_card f
      have hle : vSize f (.cycleY c) ≤ (vNY f).card := by cases c <;> omega
      change 48 * vSize f (.cycleY c) + 48 * (n / 2 - (vNY f).card) ≤ 13 * n
      omega

lemma cor46 {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i)
    (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G)
    (hbound : (dR = false ∧ 15 * (vSize f .apexX + vSize f .apexY) ≤ n) ∨
      18 * (vSize f .apexX + vSize f .apexY) ≤ n) :
    HasSparseHalf G := by
  by_cases hsm : ∀ c : VegaColor, 48 * (vBorder f c).card ≤ 5 * n
  · exact prop45 hi hb hdeg hsm
  · push Not at hsm
    rcases hsm with ⟨c0, hc0⟩
    have h41 := fact41_i hb hdeg
    have hBG := prop42_ii_blue hi hb hdeg
    have hbigRB : 5 * n < 48 * (vBorder f .red).card ∨ 5 * n < 48 * (vBorder f .blue).card := by
      cases c0
      · exact Or.inl hc0
      · exact Or.inr hc0
      · exact Or.inr (by omega)
    rcases hbound with ⟨hdR, h15⟩ | h18
    · subst hdR
      have hRG := prop42_ii_red hi hb hdeg
      rcases hbigRB with hR | hB
      · exact prop44_core hi hb hdeg .red .blue .green (by decide) (by decide) (by decide)
          (Or.inl ⟨by omega, by omega, hBG.2.1, hBG.2.2⟩)
      · exact prop44_core hi hb hdeg .blue .red .green (by decide) (by decide) (by decide)
          (Or.inl ⟨by omega, by omega, hRG.2.1, hRG.2.2⟩)
    · rcases hbigRB with hR | hB
      · exact prop44_core hi hb hdeg .red .blue .green (by decide) (by decide) (by decide)
          (Or.inr ⟨by omega, by omega⟩)
      · exact prop44_core hi hb hdeg .blue .red .green (by decide) (by decide) (by decide)
          (Or.inr ⟨by omega, by omega⟩)


private lemma lemma51 {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi3 : 3 ≤ i)
    (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G) :
    HasSparseHalf G := by
  have hi : 2 ≤ i := by omega
  by_cases h18 : 18 * (vSize f .apexX + vSize f .apexY) ≤ n
  · exact cor46 hi hb hdeg (Or.inr h18)
  · have h43 := prop43 hi hb hdeg
    have h42 := (prop42_i hb hdeg).1
    have hba := vBorderAll_card f
    have h41 := fact41_i hb hdeg
    have hBG := prop42_ii_blue hi hb hdeg
    have hR2 : 2 * (vSize f .apexX + vSize f .apexY) ≤ (vBorder f .red).card :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ i - 1)) h43.1
    have hB2 : 2 * (vSize f .apexX + vSize f .apexY) ≤ (vBorder f .blue).card :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ i - 1)) h43.2.1
    have hG2 : 2 * (vSize f .apexX + vSize f .apexY) ≤ (vBorder f .green).card :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ i - 1)) h43.2.2
    exact prop44_core hi hb hdeg .red .blue .green (by decide) (by decide) (by decide)
      (Or.inl ⟨by omega, by omega, hBG.2.1, hBG.2.2⟩)

private def vegaAllowedBool {i : ℕ} (dY dR : Bool) : VegaVertex i → Bool
  | .apexY => !dY
  | .red j => !dR || (j.val != 0)
  | _ => true

private lemma vegaAllowedBool_iff {i : ℕ} (dY dR : Bool) (v : VegaVertex i) :
    vegaAllowedBool dY dR v = true ↔ VegaAllowed dY dR v := by
  cases v with
  | apexY => cases dY <;> simp [vegaAllowedBool, VegaAllowed]
  | red j => cases dR <;> simp [vegaAllowedBool, VegaAllowed]
  | _ => simp [vegaAllowedBool, VegaAllowed]

private def vega2ToFin : VegaVertex 2 → Fin 13
  | .red ⟨0, _⟩ => 0
  | .red ⟨1, _⟩ => 1
  | .blue ⟨0, _⟩ => 2
  | .blue ⟨1, _⟩ => 3
  | .green ⟨0, _⟩ => 4
  | .cycleX .red => 5
  | .cycleX .blue => 6
  | .cycleX .green => 7
  | .cycleY .red => 8
  | .cycleY .blue => 9
  | .cycleY .green => 10
  | .apexX => 11
  | .apexY => 12

private def finToVega2 : Fin 13 → VegaVertex 2
  | 0 => .red ⟨0, by omega⟩
  | 1 => .red ⟨1, by omega⟩
  | 2 => .blue ⟨0, by omega⟩
  | 3 => .blue ⟨1, by omega⟩
  | 4 => .green ⟨0, by omega⟩
  | 5 => .cycleX .red
  | 6 => .cycleX .blue
  | 7 => .cycleX .green
  | 8 => .cycleY .red
  | 9 => .cycleY .blue
  | 10 => .cycleY .green
  | 11 => .apexX
  | 12 => .apexY

private lemma finToVega2_leftInv (v : VegaVertex 2) : finToVega2 (vega2ToFin v) = v := by
  cases v with
  | red j => fin_cases j <;> rfl
  | blue k => fin_cases k <;> rfl
  | green l => fin_cases l; rfl
  | cycleX c => cases c <;> rfl
  | cycleY c => cases c <;> rfl
  | apexX => rfl
  | apexY => rfl

private lemma vega2_forall {P : VegaVertex 2 → Prop} (h : ∀ a : Fin 13, P (finToVega2 a)) :
    ∀ v : VegaVertex 2, P v := fun v => by rw [← finToVega2_leftInv v]; exact h (vega2ToFin v)

private lemma vegaBlowup_iso2 {n : ℕ} {G : SimpleGraph (Fin n)} {dY dR dY' dR' : Bool}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G dY dR f)
    (σ τ : VegaVertex 2 → VegaVertex 2)
    (h1 : ∀ a : Fin 13, vegaAllowedBool dY dR (finToVega2 a) = true →
      vegaAllowedBool dY' dR' (σ (finToVega2 a)) = true)
    (h2 : ∀ a : Fin 13, vegaAllowedBool dY' dR' (finToVega2 a) = true →
      vegaAllowedBool dY dR (τ (finToVega2 a)) = true ∧ σ (τ (finToVega2 a)) = finToVega2 a)
    (h3 : ∀ a b : Fin 13, vegaAllowedBool dY dR (finToVega2 a) = true →
      vegaAllowedBool dY dR (finToVega2 b) = true →
      (vegaFwdBool (finToVega2 a) (finToVega2 b) || vegaFwdBool (finToVega2 b) (finToVega2 a)) =
      (vegaFwdBool (σ (finToVega2 a)) (σ (finToVega2 b)) || vegaFwdBool (σ (finToVega2 b)) (σ (finToVega2 a)))) :
    VegaBlowup G dY' dR' (σ ∘ f) := by
  have h1' : ∀ v, VegaAllowed dY dR v → VegaAllowed dY' dR' (σ v) :=
    vega2_forall (P := fun v => VegaAllowed dY dR v → VegaAllowed dY' dR' (σ v))
      fun a hv => (vegaAllowedBool_iff _ _ _).mp (h1 a ((vegaAllowedBool_iff _ _ _).mpr hv))
  have h2' : ∀ v, VegaAllowed dY' dR' v → VegaAllowed dY dR (τ v) ∧ σ (τ v) = v :=
    vega2_forall (P := fun v => VegaAllowed dY' dR' v → VegaAllowed dY dR (τ v) ∧ σ (τ v) = v)
      fun a hv => by
        have ⟨ha, he⟩ := h2 a ((vegaAllowedBool_iff _ _ _).mpr hv)
        exact ⟨(vegaAllowedBool_iff _ _ _).mp ha, he⟩
  have h3' : ∀ u v, VegaAllowed dY dR u → VegaAllowed dY dR v →
      ((VegaForward u v ∨ VegaForward v u) ↔ (VegaForward (σ u) (σ v) ∨ VegaForward (σ v) (σ u))) :=
    vega2_forall (P := fun u => ∀ v, VegaAllowed dY dR u → VegaAllowed dY dR v →
      ((VegaForward u v ∨ VegaForward v u) ↔ (VegaForward (σ u) (σ v) ∨ VegaForward (σ v) (σ u))))
      fun a => vega2_forall (P := fun v => VegaAllowed dY dR (finToVega2 a) → VegaAllowed dY dR v →
        ((VegaForward (finToVega2 a) v ∨ VegaForward v (finToVega2 a)) ↔
          (VegaForward (σ (finToVega2 a)) (σ v) ∨ VegaForward (σ v) (σ (finToVega2 a)))))
        fun b ha hb' => by
          have heq := h3 a b ((vegaAllowedBool_iff _ _ _).mpr ha) ((vegaAllowedBool_iff _ _ _).mpr hb')
          have hl : (VegaForward (finToVega2 a) (finToVega2 b) ∨ VegaForward (finToVega2 b) (finToVega2 a)) ↔
              (vegaFwdBool (finToVega2 a) (finToVega2 b) || vegaFwdBool (finToVega2 b) (finToVega2 a)) = true := by
            simp only [Bool.or_eq_true, vegaFwdBool_iff]
          have hr : (VegaForward (σ (finToVega2 a)) (σ (finToVega2 b)) ∨ VegaForward (σ (finToVega2 b)) (σ (finToVega2 a))) ↔
              (vegaFwdBool (σ (finToVega2 a)) (σ (finToVega2 b)) || vegaFwdBool (σ (finToVega2 b)) (σ (finToVega2 a))) = true := by
            simp only [Bool.or_eq_true, vegaFwdBool_iff]
          rw [hl, hr, heq]
  refine ⟨fun u => h1' (f u) (hb.1 u), ?_, ?_⟩
  · intro v hv
    obtain ⟨hτ, hστ⟩ := h2' v hv
    obtain ⟨u, hu⟩ := hb.2.1 (τ v) hτ
    exact ⟨u, by simp [Function.comp, hu, hστ]⟩
  · intro u v
    rw [hb.2.2 u v]
    have hu := hb.1 u; have hv := hb.1 v
    simp only [VegaAdj, Function.comp, hu, hv, h1' _ hu, h1' _ hv, true_and]
    exact h3' (f u) (f v) hu hv

private lemma vSize_comp_bij {n : ℕ} {f : Fin n → VegaVertex 2}
    (σ τ : VegaVertex 2 → VegaVertex 2)
    (hστ : ∀ a : Fin 13, τ (σ (finToVega2 a)) = finToVega2 a)
    (hτσ : ∀ a : Fin 13, σ (τ (finToVega2 a)) = finToVega2 a)
    (v : VegaVertex 2) : vSize (σ ∘ f) v = vSize f (τ v) := by
  have h1 := vega2_forall (P := fun x => τ (σ x) = x) hστ
  have h2 := vega2_forall (P := fun x => σ (τ x) = x) hτσ
  unfold vSize vClass
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
  constructor
  · intro h; rw [← h, h1]
  · intro h; rw [h, h2]

private lemma vDeg_comp_iso {n : ℕ} {G : SimpleGraph (Fin n)} {dY dR dY' dR' : Bool}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G dY dR f)
    (σ : VegaVertex 2 → VegaVertex 2)
    (hb' : VegaBlowup G dY' dR' (σ ∘ f))
    (v : VegaVertex 2) (hv : VegaAllowed dY dR v) :
    vDeg (σ ∘ f) (σ v) = vDeg f v := by
  obtain ⟨u, hu⟩ := hb.2.1 v hv
  have h1 : vDeg f v = (Finset.univ.filter (fun w => G.Adj u w)).card := by
    unfold vDeg; congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, vegaFwdBool_iff]
    rw [hb.2.2 u w]; simp [VegaAdj, hu, hv, hb.1 w]
  have h2 : vDeg (σ ∘ f) (σ v) = (Finset.univ.filter (fun w => G.Adj u w)).card := by
    unfold vDeg; congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, vegaFwdBool_iff]
    rw [hb'.2.2 u w]
    have hv' : VegaAllowed dY' dR' (σ v) := by
      have hu' : (σ ∘ f) u = σ v := by simp [Function.comp, hu]
      rw [← hu']; exact hb'.1 u
    have hw' : VegaAllowed dY' dR' (σ (f w)) := hb'.1 w
    simp [VegaAdj, Function.comp, hu, hv', hw']
  rw [h2, ← h1]

private def reflRB : VegaVertex 2 → VegaVertex 2
  | .red ⟨0, _⟩ => .blue ⟨1, by omega⟩
  | .red ⟨1, _⟩ => .blue ⟨0, by omega⟩
  | .blue ⟨0, _⟩ => .red ⟨1, by omega⟩
  | .blue ⟨1, _⟩ => .red ⟨0, by omega⟩
  | .green l => .green l
  | .cycleX .red => .cycleX .blue
  | .cycleX .blue => .cycleX .red
  | .cycleX .green => .cycleX .green
  | .cycleY .red => .cycleY .blue
  | .cycleY .blue => .cycleY .red
  | .cycleY .green => .cycleY .green
  | .apexX => .apexX
  | .apexY => .apexY

private def aut12 : VegaVertex 2 → VegaVertex 2
  | .apexX => .cycleY .green
  | .cycleY .green => .apexX
  | .cycleX .green => .green ⟨0, by omega⟩
  | .green ⟨0, _⟩ => .cycleX .green
  | .cycleY .red => .blue ⟨0, by omega⟩
  | .blue ⟨0, _⟩ => .cycleY .red
  | .cycleY .blue => .red ⟨1, by omega⟩
  | .red ⟨1, _⟩ => .cycleY .blue
  | v => v

private def phi2 : VegaVertex 2 → VegaVertex 2
  | .apexY => .red ⟨0, by omega⟩
  | .red ⟨0, _⟩ => .apexX
  | .apexX => .blue ⟨1, by omega⟩
  | .blue ⟨1, _⟩ => .apexY
  | .green l => .green l
  | .cycleX .green => .red ⟨1, by omega⟩
  | .red ⟨1, _⟩ => .cycleY .green
  | .cycleY .green => .blue ⟨0, by omega⟩
  | .blue ⟨0, _⟩ => .cycleX .green
  | .cycleX .red => .cycleX .blue
  | .cycleX .blue => .cycleY .blue
  | .cycleY .blue => .cycleY .red
  | .cycleY .red => .cycleX .red

private def phi2Inv (v : VegaVertex 2) : VegaVertex 2 := phi2 (phi2 (phi2 v))

private def rot11 : VegaVertex 2 → VegaVertex 2
  | .cycleX .red => .cycleY .blue
  | .cycleY .blue => .cycleX .green
  | .cycleX .green => .green ⟨0, by omega⟩
  | .green ⟨0, _⟩ => .red ⟨1, by omega⟩
  | .red ⟨1, _⟩ => .cycleX .red
  | .blue ⟨1, _⟩ => .apexX
  | .apexX => .blue ⟨0, by omega⟩
  | .blue ⟨0, _⟩ => .cycleY .red
  | .cycleY .red => .cycleY .green
  | .cycleY .green => .blue ⟨1, by omega⟩
  | v => v

private def rot11Inv (v : VegaVertex 2) : VegaVertex 2 := rot11 (rot11 (rot11 (rot11 v)))

private lemma vegaBlowup_reflRB {n : ℕ} {G : SimpleGraph (Fin n)} {dY : Bool}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G dY false f) :
    VegaBlowup G dY false (reflRB ∘ f) := by
  cases dY
  · exact vegaBlowup_iso2 hb reflRB reflRB (by decide) (by decide) (by decide)
  · exact vegaBlowup_iso2 hb reflRB reflRB (by decide) (by decide) (by decide)

private lemma vegaBlowup_aut12 {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G true false f) :
    VegaBlowup G true false (aut12 ∘ f) :=
  vegaBlowup_iso2 hb aut12 aut12 (by decide) (by decide) (by decide)

private lemma vegaBlowup_phi2_13 {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G false false f) :
    VegaBlowup G false false (phi2 ∘ f) :=
  vegaBlowup_iso2 hb phi2 phi2Inv (by decide) (by decide) (by decide)

private lemma vegaBlowup_phi2_12 {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G true false f) :
    VegaBlowup G false true (phi2 ∘ f) :=
  vegaBlowup_iso2 hb phi2 phi2Inv (by decide) (by decide) (by decide)

private lemma vegaBlowup_phi2Inv_12r {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G false true f) :
    VegaBlowup G true false (phi2Inv ∘ f) :=
  vegaBlowup_iso2 hb phi2Inv phi2 (by decide) (by decide) (by decide)

private lemma vegaBlowup_rot11 {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G true true f) :
    VegaBlowup G true true (rot11 ∘ f) :=
  vegaBlowup_iso2 hb rot11 rot11Inv (by decide) (by decide) (by decide)

private lemma vegaBlowup_rot11Inv {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G true true f) :
    VegaBlowup G true true (rot11Inv ∘ f) :=
  vegaBlowup_iso2 hb rot11Inv rot11 (by decide) (by decide) (by decide)

private lemma vBorder_green_eq_g0 {n : ℕ} (f : Fin n → VegaVertex 2) :
    (vBorder f .green).card = vSize f (.green ⟨0, by omega⟩) := by
  unfold vBorder vSize vClass; congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases hfu : f u with
  | green l => fin_cases l; simp [borderColor]
  | _ => simp [borderColor]

private lemma vBorder_blue_eq_b0_b1 {n : ℕ} (f : Fin n → VegaVertex 2) :
    (vBorder f .blue).card = vSize f (.blue ⟨0, by omega⟩) + vSize f (.blue ⟨1, by omega⟩) := by
  have hdisj : Disjoint (vClass f (.blue ⟨0, by omega⟩)) (vClass f (.blue ⟨1, by omega⟩)) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp [vClass] at h1 h2; rw [h1] at h2; cases h2
  unfold vSize; rw [← Finset.card_union_of_disjoint hdisj]
  unfold vBorder vClass; congr 1; ext u
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hfu : f u with
  | blue k => fin_cases k <;> simp [borderColor]
  | _ => simp [borderColor]

private lemma vBorder_red_eq_r1_of_dR {n : ℕ} {G : SimpleGraph (Fin n)} {dY : Bool}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G dY true f) :
    (vBorder f .red).card = vSize f (.red ⟨1, by omega⟩) := by
  unfold vBorder vSize vClass; congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hu := hb.1 u
  cases hfu : f u with
  | red j =>
    rw [hfu] at hu
    fin_cases j
    · simp [VegaAllowed] at hu
    · simp [borderColor]
  | _ => simp [borderColor]

private lemma green_slack_le_g0_sub_q {n : ℕ} {G : SimpleGraph (Fin n)} {dY : Bool}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G dY false f) (hdeg : OneThirdMinimumDegree G) :
    vColSlack3 f .green + 3 * (vSize f (.red ⟨0, by omega⟩) + vSize f (.blue ⟨1, by omega⟩)) ≤
      3 * vSize f (.green ⟨0, by omega⟩) := by
  have hmiss := fact41_ii hb hdeg (.green ⟨0, by omega⟩) trivial .green rfl
  have hM : Finset.univ.filter (fun u => borderColor (f u) ≠ some .green ∧ (borderColor (f u)).isSome ∧
      ¬ ((vegaFwdBool (.green ⟨0, by omega⟩) (f u) || vegaFwdBool (f u) (.green ⟨0, by omega⟩)) = true)) =
      vClass f (.red ⟨0, by omega⟩) ∪ vClass f (.blue ⟨1, by omega⟩) := by
    ext u
    simp only [vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hfu : f u with
    | red j => fin_cases j <;> simp [borderColor, Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
    | blue k => fin_cases k <;> simp [borderColor, Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
    | green l => fin_cases l; simp [borderColor]
    | _ => simp [borderColor]
  rw [hM] at hmiss
  have hdisj : Disjoint (vClass f (.red ⟨0, by omega⟩)) (vClass f (.blue ⟨1, by omega⟩)) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp [vClass] at h1 h2; rw [h1] at h2; cases h2
  rw [Finset.card_union_of_disjoint hdisj, vBorder_green_eq_g0] at hmiss
  unfold vSize at hmiss ⊢; omega

private lemma vega2_h44_blue {n : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G dY dR f) (hdeg : OneThirdMinimumDegree G) :
    6 * (vBorder f .blue).card + (vColSlack3 f .red + vColSlack3 f .green) ≤ 3 * (vBorderAll f).card := by
  have hxr := vDeg_eq_add_slack3 hb hdeg (.cycleX .red) trivial
  have hyr := vDeg_eq_add_slack3 hb hdeg (.cycleY .red) trivial
  have hxg := vDeg_eq_add_slack3 hb hdeg (.cycleX .green) trivial
  have hyg := vDeg_eq_add_slack3 hb hdeg (.cycleY .green) trivial
  have hdxr := vDeg_cycleX_add f .red
  have hdxg := vDeg_cycleX_add f .green
  have hdyr := vDeg_cycleY_add f .red
  have hdyg := vDeg_cycleY_add f .green
  have hba := vBorderAll_card f
  have hnx := vNX_card f
  have hny := vNY_card f
  have htot := vTotal_partition f
  have hd1 := vDeg_gt_third hb hdeg (.red ⟨1, by omega⟩) (Or.inr (by simp))
  have hd2 := vDeg_gt_third hb hdeg (.green ⟨0, by omega⟩) trivial
  have hdisj_deg : vDeg f (.red ⟨1, by omega⟩) + vDeg f (.green ⟨0, by omega⟩) ≤
      (vBorderAll f).card + vSize f (.cycleX .red) + vSize f (.cycleY .green) +
      vSize f (.cycleX .green) + vSize f (.cycleY .red) := by
    have hpt : ∀ u : Fin n,
        (if (vegaFwdBool (.red ⟨1, by omega⟩) (f u) || vegaFwdBool (f u) (.red ⟨1, by omega⟩)) = true then 1 else 0) +
        (if (vegaFwdBool (.green ⟨0, by omega⟩) (f u) || vegaFwdBool (f u) (.green ⟨0, by omega⟩)) = true then 1 else 0) ≤
        (if (borderColor (f u)).isSome then 1 else 0) +
        (if f u = .cycleX .red then 1 else 0) + (if f u = .cycleY .green then 1 else 0) +
        (if f u = .cycleX .green then 1 else 0) + (if f u = .cycleY .red then 1 else 0) := by
      intro u
      cases hfu : f u with
      | red j => fin_cases j <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
      | blue k => fin_cases k <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
      | green l => fin_cases l; simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
      | cycleX c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
      | cycleY c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
      | apexX => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
      | apexY => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward, borderColor]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun u _ => hpt u)
    simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
    exact hsum
  unfold vColSlack3
  omega

private lemma lemma52_crit {n : ℕ} {G : SimpleGraph (Fin n)} {dY : Bool}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G dY false f) (hdeg : OneThirdMinimumDegree G)
    (h1 : n ≤ 5 * (vSize f .apexX + vSize f .apexY + vSize f (.green ⟨0, by omega⟩) +
      (vSize f (.red ⟨0, by omega⟩) + vSize f (.blue ⟨1, by omega⟩))))
    (h2 : 15 * (vSize f .apexX + vSize f .apexY + vSize f (.green ⟨0, by omega⟩)) ≤
      2 * n + 15 * (vSize f (.red ⟨0, by omega⟩) + vSize f (.blue ⟨1, by omega⟩))) :
    HasSparseHalf G := by
  have hmain : ∀ (g : Fin n → VegaVertex 2), VegaBlowup G dY false g →
      vColSlack3 g .blue ≤ vColSlack3 g .red →
      n ≤ 5 * (vSize g .apexX + vSize g .apexY + vSize g (.green ⟨0, by omega⟩) +
        (vSize g (.red ⟨0, by omega⟩) + vSize g (.blue ⟨1, by omega⟩))) →
      15 * (vSize g .apexX + vSize g .apexY + vSize g (.green ⟨0, by omega⟩)) ≤
        2 * n + 15 * (vSize g (.red ⟨0, by omega⟩) + vSize g (.blue ⟨1, by omega⟩)) →
      HasSparseHalf G := by
    intro g hbg hrb hg1 hg2
    have h41 := fact41_i hbg hdeg
    have hsg := green_slack_le_g0_sub_q hbg hdeg
    have hRG := prop42_ii_red (le_refl 2) hbg hdeg
    have hBG := prop42_ii_blue (le_refl 2) hbg hdeg
    rw [vBorder_green_eq_g0] at hRG
    exact prop44_core (le_refl 2) hbg hdeg .red .blue .green (by decide) (by decide) (by decide)
      (Or.inl ⟨by omega, by omega, hBG.2.1, hBG.2.2⟩)
  by_cases hrb : vColSlack3 f .blue ≤ vColSlack3 f .red
  · exact hmain f hb hrb h1 h2
  · have hb' := vegaBlowup_reflRB hb
    have hx := vSize_comp_bij (f := f) reflRB reflRB (by decide) (by decide) .apexX
    have hy := vSize_comp_bij (f := f) reflRB reflRB (by decide) (by decide) .apexY
    have hg0 := vSize_comp_bij (f := f) reflRB reflRB (by decide) (by decide) (.green ⟨0, by omega⟩)
    have hr0 := vSize_comp_bij (f := f) reflRB reflRB (by decide) (by decide) (.red ⟨0, by omega⟩)
    have hb1 := vSize_comp_bij (f := f) reflRB reflRB (by decide) (by decide) (.blue ⟨1, by omega⟩)
    have hdxr := vDeg_comp_iso hb reflRB hb' (.cycleX .red) trivial
    have hdyr := vDeg_comp_iso hb reflRB hb' (.cycleY .red) trivial
    have hdxb := vDeg_comp_iso hb reflRB hb' (.cycleX .blue) trivial
    have hdyb := vDeg_comp_iso hb reflRB hb' (.cycleY .blue) trivial
    have hrb' : vColSlack3 (reflRB ∘ f) .blue ≤ vColSlack3 (reflRB ∘ f) .red := by
      unfold vColSlack3 vSlack3
      simp only [reflRB] at hdxr hdyr hdxb hdyb
      rw [hdxr, hdyr, hdxb, hdyb]
      unfold vColSlack3 vSlack3 at hrb
      omega
    simp only [reflRB] at hx hy hg0 hr0 hb1
    exact hmain (reflRB ∘ f) hb' hrb' (by omega) (by omega)

private lemma lemma52_13 {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G false false f) (hdeg : OneThirdMinimumDegree G) :
    HasSparseHalf G := by
  have hmain : ∀ (g : Fin n → VegaVertex 2), VegaBlowup G false false g →
      vSize g .apexX + vSize g .apexY ≤ vSize g (.red ⟨0, by omega⟩) + vSize g (.blue ⟨1, by omega⟩) →
      HasSparseHalf G := by
    intro g hbg hle
    by_cases h15 : 15 * (vSize g .apexX + vSize g .apexY) ≤ n
    · exact cor46 (le_refl 2) hbg hdeg (Or.inl ⟨rfl, h15⟩)
    · have hsg := green_slack_le_g0_sub_q hbg hdeg
      have hRG := prop42_ii_red (le_refl 2) hbg hdeg
      have hBG := prop42_ii_blue (le_refl 2) hbg hdeg
      have h42 := (prop42_i hbg hdeg).2 rfl
      have hba := vBorderAll_card g
      rw [vBorder_green_eq_g0] at hRG hBG hba
      exact lemma52_crit hbg hdeg (by omega) (by omega)
  by_cases hle : vSize f .apexX + vSize f .apexY ≤ vSize f (.red ⟨0, by omega⟩) + vSize f (.blue ⟨1, by omega⟩)
  · exact hmain f hb hle
  · have hb' := vegaBlowup_phi2_13 hb
    have hx := vSize_comp_bij (f := f) phi2 phi2Inv (by decide) (by decide) .apexX
    have hy := vSize_comp_bij (f := f) phi2 phi2Inv (by decide) (by decide) .apexY
    have hr0 := vSize_comp_bij (f := f) phi2 phi2Inv (by decide) (by decide) (.red ⟨0, by omega⟩)
    have hb1 := vSize_comp_bij (f := f) phi2 phi2Inv (by decide) (by decide) (.blue ⟨1, by omega⟩)
    simp only [phi2Inv, phi2] at hx hy hr0 hb1
    exact hmain (phi2 ∘ f) hb' (by omega)

private lemma lemma52_12 {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G true false f) (hdeg : OneThirdMinimumDegree G) :
    HasSparseHalf G := by
  have hmain : ∀ (g : Fin n → VegaVertex 2), VegaBlowup G true false g →
      vSize g .apexX + vSize g (.green ⟨0, by omega⟩) ≤
        vSize g (.cycleY .green) + vSize g (.cycleX .green) →
      HasSparseHalf G := by
    intro g hbg hle
    have hy0 := vSize_apexY_zero_of_dY hbg
    by_cases h15x : 15 * (vSize g .apexX + vSize g .apexY) ≤ n
    · exact cor46 (le_refl 2) hbg hdeg (Or.inl ⟨rfl, h15x⟩)
    have hbg_aut := vegaBlowup_aut12 hbg
    have hy0_aut := vSize_apexY_zero_of_dY hbg_aut
    have hx_aut := vSize_comp_bij (f := g) aut12 aut12 (by decide) (by decide) .apexX
    simp only [aut12] at hx_aut
    by_cases h15yg : 15 * (vSize (aut12 ∘ g) .apexX + vSize (aut12 ∘ g) .apexY) ≤ n
    · exact cor46 (le_refl 2) hbg_aut hdeg (Or.inl ⟨rfl, h15yg⟩)
    have hbg' := vegaBlowup_phi2_12 hbg
    have h_ax' := vSize_comp_bij (f := g) phi2 phi2Inv (by decide) (by decide) .apexX
    have h_ay' := vSize_comp_bij (f := g) phi2 phi2Inv (by decide) (by decide) .apexY
    have h_b0' := vSize_comp_bij (f := g) phi2 phi2Inv (by decide) (by decide) (.blue ⟨0, by omega⟩)
    have h_b1' := vSize_comp_bij (f := g) phi2 phi2Inv (by decide) (by decide) (.blue ⟨1, by omega⟩)
    have h_r1' := vSize_comp_bij (f := g) phi2 phi2Inv (by decide) (by decide) (.red ⟨1, by omega⟩)
    have h_g0' := vSize_comp_bij (f := g) phi2 phi2Inv (by decide) (by decide) (.green ⟨0, by omega⟩)
    simp only [phi2Inv, phi2] at h_ax' h_ay' h_b0' h_b1' h_r1' h_g0'
    have hB' := vBorder_blue_eq_b0_b1 (phi2 ∘ g)
    have hR' := vBorder_red_eq_r1_of_dR hbg'
    have hG' := vBorder_green_eq_g0 (phi2 ∘ g)
    have hba' := vBorderAll_card (phi2 ∘ g)
    have h42' := (prop42_i hbg' hdeg).2 rfl
    have h41' := fact41_i hbg' hdeg
    have h44' := vega2_h44_blue hbg' hdeg
    by_cases hS6 : 6 * (vColSlack3 (phi2 ∘ g) .red + vColSlack3 (phi2 ∘ g) .green) ≤ n
    · exact prop44_core (le_refl 2) hbg' hdeg .blue .red .green (by decide) (by decide) (by decide)
        (Or.inr ⟨hS6, by omega⟩)
    · by_cases hc1 : n ≤ 5 * (vSize g .apexX + vSize g .apexY + vSize g (.green ⟨0, by omega⟩) +
          (vSize g (.red ⟨0, by omega⟩) + vSize g (.blue ⟨1, by omega⟩)))
      · exact lemma52_crit hbg hdeg hc1 (by omega)
      · have hsg := green_slack_le_g0_sub_q hbg hdeg
        have hBG' := prop42_ii_blue (le_refl 2) hbg' hdeg
        exact prop44_core (le_refl 2) hbg' hdeg .red .blue .green (by decide) (by decide) (by decide)
          (Or.inl ⟨by omega, by omega, hBG'.2.1, hBG'.2.2⟩)
  by_cases hle : vSize f .apexX + vSize f (.green ⟨0, by omega⟩) ≤
      vSize f (.cycleY .green) + vSize f (.cycleX .green)
  · exact hmain f hb hle
  · have hb' := vegaBlowup_aut12 hb
    have hx := vSize_comp_bij (f := f) aut12 aut12 (by decide) (by decide) .apexX
    have hg0 := vSize_comp_bij (f := f) aut12 aut12 (by decide) (by decide) (.green ⟨0, by omega⟩)
    have hyg := vSize_comp_bij (f := f) aut12 aut12 (by decide) (by decide) (.cycleY .green)
    have hxg := vSize_comp_bij (f := f) aut12 aut12 (by decide) (by decide) (.cycleX .green)
    simp only [aut12] at hx hg0 hyg hxg
    exact hmain (aut12 ∘ f) hb' (by omega)

private lemma lemma52_12r {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G false true f) (hdeg : OneThirdMinimumDegree G) :
    HasSparseHalf G :=
  lemma52_12 (vegaBlowup_phi2Inv_12r hb) hdeg

private def gU : Fin 5 → VegaVertex 2
  | 0 => .cycleX .red
  | 1 => .cycleY .blue
  | 2 => .cycleX .green
  | 3 => .green ⟨0, by omega⟩
  | 4 => .red ⟨1, by omega⟩

private def gW : Fin 5 → VegaVertex 2
  | 0 => .blue ⟨1, by omega⟩
  | 1 => .apexX
  | 2 => .blue ⟨0, by omega⟩
  | 3 => .cycleY .red
  | 4 => .cycleY .green

private def rot11Pow : ℕ → VegaVertex 2 → VegaVertex 2
  | 0, v => v
  | k + 1, v => rot11 (rot11Pow k v)

private lemma vegaBlowup_rot11Pow {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G true true f) :
    ∀ k : ℕ, VegaBlowup G true true (rot11Pow k ∘ f)
  | 0 => hb
  | k + 1 => vegaBlowup_rot11 (vegaBlowup_rot11Pow hb k)

private lemma lemma53_core {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G true true f) (hdeg : OneThirdMinimumDegree G)
    (hw_gt : ∀ j : Fin 5, n < 18 * vSize f (gW j))
    (hcase : n ≤ 10 * vSize f (gU 2) ∨
      ((∀ j : Fin 5, 10 * vSize f (gU j) < n) ∧ (∀ j : Fin 5, vSize f (gW 2) ≤ vSize f (gW j)))) :
    HasSparseHalf G := by
  have hy0 := vSize_apexY_zero_of_dY hb
  have h1 : VegaBlowup G true true (rot11Inv ∘ f) := vegaBlowup_rot11Inv hb
  have hy0_1 := vSize_apexY_zero_of_dY h1
  have h_ax1 := vSize_comp_bij (f := f) rot11Inv rot11 (by decide) (by decide) .apexX
  have h_b01 := vSize_comp_bij (f := f) rot11Inv rot11 (by decide) (by decide) (.blue ⟨0, by omega⟩)
  have h_b11 := vSize_comp_bij (f := f) rot11Inv rot11 (by decide) (by decide) (.blue ⟨1, by omega⟩)
  simp only [rot11] at h_ax1 h_b01 h_b11
  have hB1 := vBorder_blue_eq_b0_b1 (rot11Inv ∘ f)
  have h41_1 := fact41_i h1 hdeg
  have hw1 := hw_gt 1; have hw3 := hw_gt 3; have hw2 := hw_gt 2
  simp only [gW] at hw1 hw3 hw2
  by_cases hS6 : 6 * (vColSlack3 (rot11Inv ∘ f) .red + vColSlack3 (rot11Inv ∘ f) .green) ≤ n
  · exact prop44_core (le_refl 2) h1 hdeg .blue .red .green (by decide) (by decide) (by decide)
      (Or.inr ⟨hS6, by omega⟩)
  -- So 6 * (s(z) + s(u2)) + n < 18 * |w2|
  have hdz_1 := vDeg_comp_iso hb rot11Inv h1 (.cycleX .blue) trivial
  have hdu2_1 := vDeg_comp_iso hb rot11Inv h1 (.cycleX .green) trivial
  simp only [rot11Inv, rot11] at hdz_1 hdu2_1
  have hslack_z_u2 : 6 * (vSlack3 f (.cycleX .blue) + vSlack3 f (.cycleX .green)) + n < 18 * vSize f (.blue ⟨0, by omega⟩) := by
    have hsb1 : vColSlack3 (rot11Inv ∘ f) .blue = vSlack3 f (.cycleX .blue) + vSlack3 f (.cycleX .green) := by
      unfold vColSlack3 vSlack3; rw [hdz_1, hdu2_1]
    omega
  -- Inclusion-exclusion for U = {z, u2, u0, u4} = {cX b, cX g, cX r, r1}
  have hU_eq : vSize f (.cycleX .blue) + vSize f (.cycleX .green) + vSize f (.cycleX .red) +
      vSize f (.red ⟨1, by omega⟩) + vDeg f (.cycleX .blue) + vDeg f (.cycleX .green) =
      n + vSize f .apexX + vSize f (.cycleY .red) := by
    have hpt : ∀ u : Fin n,
        (if f u = .cycleX .blue then 1 else 0) + (if f u = .cycleX .green then 1 else 0) +
        (if f u = .cycleX .red then 1 else 0) + (if f u = .red ⟨1, by omega⟩ then 1 else 0) +
        (if (vegaFwdBool (.cycleX .blue) (f u) || vegaFwdBool (f u) (.cycleX .blue)) = true then 1 else 0) +
        (if (vegaFwdBool (.cycleX .green) (f u) || vegaFwdBool (f u) (.cycleX .green)) = true then 1 else 0) =
        1 + (if f u = .apexX then 1 else 0) + (if f u = .cycleY .red then 1 else 0) := by
      intro u
      have hu := hb.1 u
      cases hfu : f u with
      | red j =>
        rw [hfu] at hu; fin_cases j
        · simp [VegaAllowed] at hu
        · simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
      | blue k => fin_cases k <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
      | green l => fin_cases l; simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
      | cycleX c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
      | cycleY c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
      | apexX => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
      | apexY => rw [hfu] at hu; simp [VegaAllowed] at hu
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun u _ => hpt u)
    simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hdz_eq := vDeg_eq_add_slack3 hb hdeg (.cycleX .blue) trivial
  have hdu2_eq := vDeg_eq_add_slack3 hb hdeg (.cycleX .green) trivial
  rcases hcase with hu2_big | ⟨hu_small, hw2_min⟩
  · -- Case A: 10 * |u2| >= n. Rotate by +2 so u2 = .cycleX .green -> .red 1!
    simp only [gU] at hu2_big
    have h2 : VegaBlowup G true true (rot11Pow 2 ∘ f) := vegaBlowup_rot11Pow hb 2
    have hR2 := vBorder_red_eq_r1_of_dR h2
    have h_r1_2 : vSize (rot11Pow 2 ∘ f) (.red ⟨1, by omega⟩) = vSize f (.cycleX .green) :=
      vSize_comp_bij (f := f) (rot11Pow 2) (rot11Pow 3) (by decide) (by decide) (.red ⟨1, by omega⟩)
    have h_xb_2 : vSize (rot11Pow 2 ∘ f) (.cycleX .blue) = vSize f (.cycleX .blue) :=
      vSize_comp_bij (f := f) (rot11Pow 2) (rot11Pow 3) (by decide) (by decide) (.cycleX .blue)
    have h_yb_2 : vSize (rot11Pow 2 ∘ f) (.cycleY .blue) = vSize f (.red ⟨1, by omega⟩) :=
      vSize_comp_bij (f := f) (rot11Pow 2) (rot11Pow 3) (by decide) (by decide) (.cycleY .blue)
    have h_xg_2 : vSize (rot11Pow 2 ∘ f) (.cycleX .green) = vSize f (.cycleX .red) :=
      vSize_comp_bij (f := f) (rot11Pow 2) (rot11Pow 3) (by decide) (by decide) (.cycleX .green)
    have h_yg_2 : vSize (rot11Pow 2 ∘ f) (.cycleY .green) = vSize f (.blue ⟨0, by omega⟩) :=
      vSize_comp_bij (f := f) (rot11Pow 2) (rot11Pow 3) (by decide) (by decide) (.cycleY .green)
    -- Compute h43 on rot11Pow 2 ∘ f
    have hxb2 := vDeg_eq_add_slack3 h2 hdeg (.cycleX .blue) trivial
    have hyb2 := vDeg_eq_add_slack3 h2 hdeg (.cycleY .blue) trivial
    have hxg2 := vDeg_eq_add_slack3 h2 hdeg (.cycleX .green) trivial
    have hyg2 := vDeg_eq_add_slack3 h2 hdeg (.cycleY .green) trivial
    have hdxb2 := vDeg_cycleX_add (rot11Pow 2 ∘ f) .blue
    have hdyb2 := vDeg_cycleY_add (rot11Pow 2 ∘ f) .blue
    have hdxg2 := vDeg_cycleX_add (rot11Pow 2 ∘ f) .green
    have hdyg2 := vDeg_cycleY_add (rot11Pow 2 ∘ f) .green
    have hba2 := vBorderAll_card (rot11Pow 2 ∘ f)
    have hnx2 := vNX_card (rot11Pow 2 ∘ f)
    have hny2 := vNY_card (rot11Pow 2 ∘ f)
    have htot2 := vTotal_partition (rot11Pow 2 ∘ f)
    have hBG2 := prop42_ii_blue (le_refl 2) h2 hdeg
    have hsb_sg : 5 * (vColSlack3 (rot11Pow 2 ∘ f) .blue + vColSlack3 (rot11Pow 2 ∘ f) .green) ≤ n := by
      unfold vColSlack3; omega
    exact prop44_core (le_refl 2) h2 hdeg .red .blue .green (by decide) (by decide) (by decide)
      (Or.inl ⟨hsb_sg, by omega, hBG2.2.1, hBG2.2.2⟩)
  · -- Case B: all 10 * |u_j| < n and |w_2| is smallest shadow
    have hu0 := hu_small 0; have hu2 := hu_small 2; have hu4 := hu_small 4
    simp only [gU] at hu0 hu2 hu4
    have hw2_1 := hw2_min 1; have hw2_3 := hw2_min 3
    simp only [gW] at hw2_1 hw2_3
    -- 6 * |z| < n from summing degrees of the 5 pentagon vertices
    have hz_small : 6 * vSize f (.cycleX .blue) < n := by
      have hd0 := vDeg_gt_third hb hdeg (.cycleX .red) trivial
      have hd1 := vDeg_gt_third hb hdeg (.cycleY .blue) trivial
      have hd2 := vDeg_gt_third hb hdeg (.cycleX .green) trivial
      have hd3 := vDeg_gt_third hb hdeg (.green ⟨0, by omega⟩) trivial
      have hd4 := vDeg_gt_third hb hdeg (.red ⟨1, by omega⟩) (Or.inr (by simp))
      have hsum5 : vDeg f (.cycleX .red) + vDeg f (.cycleY .blue) + vDeg f (.cycleX .green) +
          vDeg f (.green ⟨0, by omega⟩) + vDeg f (.red ⟨1, by omega⟩) + 2 * vSize f (.cycleX .blue) = 2 * n := by
        have hpt : ∀ u : Fin n,
            (if (vegaFwdBool (.cycleX .red) (f u) || vegaFwdBool (f u) (.cycleX .red)) = true then 1 else 0) +
            (if (vegaFwdBool (.cycleY .blue) (f u) || vegaFwdBool (f u) (.cycleY .blue)) = true then 1 else 0) +
            (if (vegaFwdBool (.cycleX .green) (f u) || vegaFwdBool (f u) (.cycleX .green)) = true then 1 else 0) +
            (if (vegaFwdBool (.green ⟨0, by omega⟩) (f u) || vegaFwdBool (f u) (.green ⟨0, by omega⟩)) = true then 1 else 0) +
            (if (vegaFwdBool (.red ⟨1, by omega⟩) (f u) || vegaFwdBool (f u) (.red ⟨1, by omega⟩)) = true then 1 else 0) +
            2 * (if f u = .cycleX .blue then 1 else 0) = 2 := by
          intro u
          have hu := hb.1 u
          cases hfu : f u with
          | red j =>
            rw [hfu] at hu; fin_cases j
            · simp [VegaAllowed] at hu
            · simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
          | blue k => fin_cases k <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
          | green l => fin_cases l; simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
          | cycleX c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
          | cycleY c => cases c <;> simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
          | apexX => simp [Bool.or_eq_true, vegaFwdBool_iff, VegaForward]
          | apexY => rw [hfu] at hu; simp [VegaAllowed] at hu
        have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun u _ => hpt u)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        unfold vDeg vSize vClass; linarith only [hsum]
      omega
    -- Build U = Vz ∪ Vu2 ∪ Vu0 ∪ Vu4
    set U : Finset (Fin n) :=
      (vClass f (.cycleX .blue) ∪ vClass f (.cycleX .green)) ∪
      (vClass f (.cycleX .red) ∪ vClass f (.red ⟨1, by omega⟩))
    have hU_card : U.card = vSize f (.cycleX .blue) + vSize f (.cycleX .green) +
        vSize f (.cycleX .red) + vSize f (.red ⟨1, by omega⟩) := by
      have hd1 : Disjoint (vClass f (.cycleX .blue)) (vClass f (.cycleX .green)) := by
        rw [Finset.disjoint_left]; intro u h1 h2; simp [vClass] at h1 h2; rw [h1] at h2; cases h2
      have hd2 : Disjoint (vClass f (.cycleX .red)) (vClass f (.red ⟨1, by omega⟩)) := by
        rw [Finset.disjoint_left]; intro u h1 h2; simp [vClass] at h1 h2; rw [h1] at h2; cases h2
      have hd3 : Disjoint (vClass f (.cycleX .blue) ∪ vClass f (.cycleX .green))
          (vClass f (.cycleX .red) ∪ vClass f (.red ⟨1, by omega⟩)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        simp only [vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> cases h2
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      unfold vSize; ring
    have hU_le : U.card ≤ n / 2 := by omega
    set m := n / 2 - U.card
    have hm_bound : 18 * m < n := by omega
    have hm_le_w2 : m ≤ (vClass f (.blue ⟨0, by omega⟩)).card := by unfold vSize at hw2; omega
    obtain ⟨A, hAw2, hAcard⟩ := Finset.exists_subset_card_eq hm_le_w2
    have hUA_disj : Disjoint U A := by
      refine Disjoint.mono_right hAw2 ?_
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [U, vClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with (h1 | h1) | (h1 | h1) <;> rw [h1] at h2 <;> cases h2
    have hScard : (U ∪ A).card = n / 2 := by
      rw [Finset.card_union_of_disjoint hUA_disj, hAcard]; exact Nat.add_sub_of_le hU_le
    have hcov : ∀ u ∈ U ∪ A, ∀ w ∈ U ∪ A, G.Adj u w →
        (u ∈ vClass f (.cycleX .red) ∧ w ∈ vClass f (.red ⟨1, by omega⟩)) ∨
        (u ∈ vClass f (.red ⟨1, by omega⟩) ∧ w ∈ vClass f (.cycleX .red)) ∨
        (u ∈ vClass f (.cycleX .blue) ∧ w ∈ A) ∨
        (u ∈ A ∧ w ∈ vClass f (.cycleX .blue)) := by
      intro u hu w hw hadj
      have hfw := ((hb.2.2 u w).mp hadj).2.2
      have hsplit : ∀ z ∈ U ∪ A, z ∈ vClass f (.cycleX .blue) ∨ z ∈ vClass f (.cycleX .green) ∨
          z ∈ vClass f (.cycleX .red) ∨ z ∈ vClass f (.red ⟨1, by omega⟩) ∨ z ∈ A := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzU | hzA
        · simp only [U, Finset.mem_union] at hzU
          rcases hzU with (h | h) | (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hzA)))
      rcases hsplit u hu with hu1 | hu1 | hu1 | hu1 | hu1 <;>
        rcases hsplit w hw with hw1 | hw1 | hw1 | hw1 | hw1
      all_goals try exact Or.inl ⟨hu1, hw1⟩
      all_goals try exact Or.inr (Or.inl ⟨hu1, hw1⟩)
      all_goals try exact Or.inr (Or.inr (Or.inl ⟨hu1, hw1⟩))
      all_goals try exact Or.inr (Or.inr (Or.inr ⟨hu1, hw1⟩))
      all_goals (
        try (have := hAw2 hu1; simp only [vClass, Finset.mem_filter, Finset.mem_univ, true_and] at this; rw [this] at hfw)
        try (have := hAw2 hw1; simp only [vClass, Finset.mem_filter, Finset.mem_univ, true_and] at this; rw [this] at hfw)
        try (simp only [vClass, Finset.mem_filter, Finset.mem_univ, true_and] at hu1; rw [hu1] at hfw)
        try (simp only [vClass, Finset.mem_filter, Finset.mem_univ, true_and] at hw1; rw [hw1] at hfw)
        simp [VegaForward] at hfw
      )
    have hE := vegaEdgeCount_le_two_bipartite G (U ∪ A)
      (vClass f (.cycleX .red)) (vClass f (.red ⟨1, by omega⟩))
      (vClass f (.cycleX .blue)) A hcov
    rw [hAcard] at hE
    refine ⟨U ∪ A, hScard, ?_⟩
    change 50 * vegaEdgeCount G (U ∪ A) ≤ n ^ 2
    have h100 : 100 * (vSize f (.cycleX .red) * vSize f (.red ⟨1, by omega⟩)) ≤ n ^ 2 := by
      nlinarith only [hu0, hu4]
    have h108 : 108 * (vSize f (.cycleX .blue) * m) ≤ n ^ 2 := by
      nlinarith only [hz_small, hm_bound]
    unfold vSize at h100 h108
    omega

private lemma lemma53 {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → VegaVertex 2} (hb : VegaBlowup G true true f) (hdeg : OneThirdMinimumDegree G) :
    HasSparseHalf G := by
  -- Check if any shadow class w_j has 18 * |w_j| <= n (then cor46 applies after rotating w_j to w_1 = apexX)
  by_cases hw : ∀ j : Fin 5, n < 18 * vSize f (gW j)
  · -- Either some u_j has 10 * |u_j| >= n, or all have 10 * |u_j| < n and we pick min w_j
    have hrot_apply : ∀ k : ℕ, (∀ j : Fin 5, n < 18 * vSize (rot11Pow k ∘ f) (gW j)) := by
      intro k j
      have h1 : ∀ r : ℕ, ∀ v : Fin 5, ∃ v' : Fin 5, vSize (rot11Pow r ∘ f) (gW v) = vSize f (gW v') := by
        intro r
        induction r with
        | zero => intro v; exact ⟨v, rfl⟩
        | succ r ih =>
          intro v
          have hstep : ∃ u : Fin 5, vSize (rot11 ∘ (rot11Pow r ∘ f)) (gW v) = vSize (rot11Pow r ∘ f) (gW u) := by
            have hb_step := vSize_comp_bij (f := rot11Pow r ∘ f) rot11 rot11Inv (by decide) (by decide) (gW v)
            fin_cases v <;> simp only [gW, rot11Inv, rot11] at hb_step
            · exact ⟨4, hb_step⟩
            · exact ⟨0, hb_step⟩
            · exact ⟨1, hb_step⟩
            · exact ⟨2, hb_step⟩
            · exact ⟨3, hb_step⟩
          obtain ⟨u, hu⟩ := hstep
          obtain ⟨v', hv'⟩ := ih u
          exact ⟨v', hu.trans hv'⟩
      obtain ⟨j', hj'⟩ := h1 k j
      rw [hj']; exact hw j'
    have hrot_u : ∀ k : ℕ, ∀ v : Fin 5, ∃ v' : Fin 5, vSize (rot11Pow k ∘ f) (gU v) = vSize f (gU v') := by
      intro k
      induction k with
      | zero => intro v; exact ⟨v, rfl⟩
      | succ k ih =>
        intro v
        have hstep : ∃ u : Fin 5, vSize (rot11 ∘ (rot11Pow k ∘ f)) (gU v) = vSize (rot11Pow k ∘ f) (gU u) := by
          have hb_step := vSize_comp_bij (f := rot11Pow k ∘ f) rot11 rot11Inv (by decide) (by decide) (gU v)
          fin_cases v <;> simp only [gU, rot11Inv, rot11] at hb_step
          · exact ⟨4, hb_step⟩
          · exact ⟨0, hb_step⟩
          · exact ⟨1, hb_step⟩
          · exact ⟨2, hb_step⟩
          · exact ⟨3, hb_step⟩
        obtain ⟨u, hu⟩ := hstep
        obtain ⟨v', hv'⟩ := ih u
        exact ⟨v', hu.trans hv'⟩
    have hrot_w : ∀ k : ℕ, ∀ v : Fin 5, ∃ v' : Fin 5, vSize (rot11Pow k ∘ f) (gW v) = vSize f (gW v') := by
      intro k
      induction k with
      | zero => intro v; exact ⟨v, rfl⟩
      | succ k ih =>
        intro v
        have hstep : ∃ u : Fin 5, vSize (rot11 ∘ (rot11Pow k ∘ f)) (gW v) = vSize (rot11Pow k ∘ f) (gW u) := by
          have hb_step := vSize_comp_bij (f := rot11Pow k ∘ f) rot11 rot11Inv (by decide) (by decide) (gW v)
          fin_cases v <;> simp only [gW, rot11Inv, rot11] at hb_step
          · exact ⟨4, hb_step⟩
          · exact ⟨0, hb_step⟩
          · exact ⟨1, hb_step⟩
          · exact ⟨2, hb_step⟩
          · exact ⟨3, hb_step⟩
        obtain ⟨u, hu⟩ := hstep
        obtain ⟨v', hv'⟩ := ih u
        exact ⟨v', hu.trans hv'⟩
    by_cases hu : ∃ j : Fin 5, n ≤ 10 * vSize f (gU j)
    · rcases hu with ⟨j, hj⟩
      fin_cases j
      · have h : vSize (rot11Pow 2 ∘ f) (gU 2) = vSize f (gU 0) :=
          vSize_comp_bij (f := f) (rot11Pow 2) (rot11Pow 3) (by decide) (by decide) (gU 2)
        exact lemma53_core (vegaBlowup_rot11Pow hb 2) hdeg (hrot_apply 2) (Or.inl (by rw [h]; exact hj))
      · have h : vSize (rot11Pow 1 ∘ f) (gU 2) = vSize f (gU 1) :=
          vSize_comp_bij (f := f) (rot11Pow 1) (rot11Pow 4) (by decide) (by decide) (gU 2)
        exact lemma53_core (vegaBlowup_rot11Pow hb 1) hdeg (hrot_apply 1) (Or.inl (by rw [h]; exact hj))
      · exact lemma53_core hb hdeg hw (Or.inl hj)
      · have h : vSize (rot11Pow 4 ∘ f) (gU 2) = vSize f (gU 3) :=
          vSize_comp_bij (f := f) (rot11Pow 4) (rot11Pow 1) (by decide) (by decide) (gU 2)
        exact lemma53_core (vegaBlowup_rot11Pow hb 4) hdeg (hrot_apply 4) (Or.inl (by rw [h]; exact hj))
      · have h : vSize (rot11Pow 3 ∘ f) (gU 2) = vSize f (gU 4) :=
          vSize_comp_bij (f := f) (rot11Pow 3) (rot11Pow 2) (by decide) (by decide) (gU 2)
        exact lemma53_core (vegaBlowup_rot11Pow hb 3) hdeg (hrot_apply 3) (Or.inl (by rw [h]; exact hj))
    · push Not at hu
      obtain ⟨j0, _, hj0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5)) (fun j => vSize f (gW j)) ⟨0, Finset.mem_univ _⟩
      have hmin : ∀ j : Fin 5, vSize f (gW j0) ≤ vSize f (gW j) := fun j => hj0_min j (Finset.mem_univ j)
      have hbuild : ∀ k : ℕ, vSize (rot11Pow k ∘ f) (gW 2) = vSize f (gW j0) → HasSparseHalf G := by
        intro k hk
        refine lemma53_core (vegaBlowup_rot11Pow hb k) hdeg (hrot_apply k) (Or.inr ⟨?_, ?_⟩)
        · intro j; obtain ⟨j', hj'⟩ := hrot_u k j; rw [hj']; exact hu j'
        · intro j; obtain ⟨j', hj'⟩ := hrot_w k j; rw [hk, hj']; exact hmin j'
      fin_cases j0
      · exact hbuild 2 (by
          have h := vSize_comp_bij (f := f) (rot11Pow 2) (rot11Pow 3) (by decide) (by decide) (gW 2)
          simpa only [gW, rot11Pow, rot11] using h)
      · exact hbuild 1 (by
          have h := vSize_comp_bij (f := f) (rot11Pow 1) (rot11Pow 4) (by decide) (by decide) (gW 2)
          simpa only [gW, rot11Pow, rot11] using h)
      · exact hbuild 0 rfl
      · exact hbuild 4 (by
          have h := vSize_comp_bij (f := f) (rot11Pow 4) (rot11Pow 1) (by decide) (by decide) (gW 2)
          simpa only [gW, rot11Pow, rot11] using h)
      · exact hbuild 3 (by
          have h := vSize_comp_bij (f := f) (rot11Pow 3) (rot11Pow 2) (by decide) (by decide) (gW 2)
          simpa only [gW, rot11Pow, rot11] using h)
  · push Not at hw
    rcases hw with ⟨j, hj⟩
    fin_cases j
    · have hb' := vegaBlowup_rot11Pow hb 1
      have hy0 := vSize_apexY_zero_of_dY hb'
      have hx : vSize (rot11Pow 1 ∘ f) .apexX = vSize f (gW 0) :=
        vSize_comp_bij (f := f) (rot11Pow 1) (rot11Pow 4) (by decide) (by decide) .apexX
      exact cor46 (le_refl 2) hb' hdeg (Or.inr (by rw [hx, hy0, add_zero]; exact hj))
    · have hy0 := vSize_apexY_zero_of_dY hb
      simp only [gW] at hj
      exact cor46 (le_refl 2) hb hdeg (Or.inr (by omega))
    · have hb' := vegaBlowup_rot11Pow hb 4
      have hy0 := vSize_apexY_zero_of_dY hb'
      have hx : vSize (rot11Pow 4 ∘ f) .apexX = vSize f (gW 2) :=
        vSize_comp_bij (f := f) (rot11Pow 4) (rot11Pow 1) (by decide) (by decide) .apexX
      exact cor46 (le_refl 2) hb' hdeg (Or.inr (by rw [hx, hy0, add_zero]; exact hj))
    · have hb' := vegaBlowup_rot11Pow hb 3
      have hy0 := vSize_apexY_zero_of_dY hb'
      have hx : vSize (rot11Pow 3 ∘ f) .apexX = vSize f (gW 3) :=
        vSize_comp_bij (f := f) (rot11Pow 3) (rot11Pow 2) (by decide) (by decide) .apexX
      exact cor46 (le_refl 2) hb' hdeg (Or.inr (by rw [hx, hy0, add_zero]; exact hj))
    · have hb' := vegaBlowup_rot11Pow hb 2
      have hy0 := vSize_apexY_zero_of_dY hb'
      have hx : vSize (rot11Pow 2 ∘ f) .apexX = vSize f (gW 4) :=
        vSize_comp_bij (f := f) (rot11Pow 2) (rot11Pow 3) (by decide) (by decide) .apexX
      exact cor46 (le_refl 2) hb' hdeg (Or.inr (by rw [hx, hy0, add_zero]; exact hj))

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f hb hdeg
  by_cases hi3 : 3 ≤ i
  · exact lemma51 hi3 hb hdeg
  · have hi2 : i = 2 := by omega
    subst hi2
    cases dY <;> cases dR
    · exact lemma52_13 hb hdeg
    · exact lemma52_12r hb hdeg
    · exact lemma52_12 hb hdeg
    · exact lemma53 hb hdeg
