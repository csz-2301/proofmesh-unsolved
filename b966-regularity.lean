import Mathlib

open Finset

theorem goal : (
  ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → Even n →
    ∀ c : Sym2 (Fin (6 * n + 1)) → Fin 6, (∀ v : Fin (6 * n + 1), ∀ i : Fin 6,
      Set.ncard {e : Sym2 (Fin (6 * n + 1)) |
        e ∈ (⊤ : SimpleGraph (Fin (6 * n + 1))).edgeSet ∧ c e = i ∧ v ∈ e}
        = (6 * n + 1) / 6) →
      15 * (6 * n + 1)^5 < (Finset.univ.filter (fun f : Fin 6 → Fin (6 * n + 1) =>
        Function.Injective f ∧ (∀ u v x y : Fin 6,
          (SimpleGraph.cycleGraph 6).Adj u v →
          (SimpleGraph.cycleGraph 6).Adj x y →
          Sym2.mk u v ≠ Sym2.mk x y →
          c (Sym2.mk (f u) (f v)) ≠ c (Sym2.mk (f x) (f y))))).card ∨
        ∃ I : Finset (Fin 6), ∃ A : Finset (Fin (6 * n + 1)),
          I.card = 3 ∧ 10^14 * ((⊤ : SimpleGraph (Fin (6 * n + 1))).edgeFinset.filter (fun e =>
          (c e ∈ I ∧ ((∀ v ∈ e, v ∈ A) ∨ (∀ v ∈ e, v ∉ A))) ∨
          (c e ∉ I ∧ (∃ v ∈ e, v ∈ A) ∧ (∃ v ∈ e, v ∉ A)))).card ≤ n^2) := by
  classical
  refine ⟨40000, ?_⟩
  intro n hn hEven c hc
  -- each vertex has exactly n incident edges of each color
  have hN : ∀ v : Fin (6 * n + 1), ∀ i : Fin 6,
      ({w : Fin (6 * n + 1) | w ≠ v ∧ c (Sym2.mk v w) = i}).ncard = n := by
    intro v i
    have heq : {e : Sym2 (Fin (6 * n + 1)) |
        e ∈ (⊤ : SimpleGraph (Fin (6 * n + 1))).edgeSet ∧ c e = i ∧ v ∈ e}
        = (fun w : Fin (6 * n + 1) => Sym2.mk v w) ''
          {w : Fin (6 * n + 1) | w ≠ v ∧ c (Sym2.mk v w) = i} := by
      apply le_antisymm
      · intro e he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp (by simpa using he.2.2)
        have hw1 : w ≠ v := fun hv => by
          have hid : (Sym2.mk v w).IsDiag := Sym2.mk_isDiag_iff.mpr hv.symm
          rw [SimpleGraph.edgeSet_top] at he
          simp only [Set.mem_compl_iff, Sym2.mem_diagSet] at he
          exact he.1 hid
        have hw2 : c (Sym2.mk v w) = i := he.2.1
        exact ⟨w, ⟨hw1, hw2⟩, rfl⟩
      · intro e he
        obtain ⟨w, hw, rfl⟩ := he
        exact ⟨by
          simp only [SimpleGraph.edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet]
          intro hid
          exact hw.1 (Sym2.mk_isDiag_iff.mp (Eq.mp rfl hid)).symm, Eq.mp rfl.symm hw.2,
          Eq.mp rfl.symm (Sym2.mem_mk_left v w)⟩
    have hc' := hc v i
    rw [heq] at hc'
    rw [Set.InjOn.ncard_image (f := fun w : Fin (6 * n + 1) => Sym2.mk v w) (by
      intro w₁ hw₁ w₂ hw₂ h
      have h' : Sym2.mk v w₂ = Sym2.mk v w₁ := by simpa using h.symm
      have hw : w₂ ∈ (Sym2.mk v w₁ : Set (Fin (6 * n + 1))) :=
        h' ▸ Sym2.mem_mk_right v w₂
      have hw' : w₂ = v ∨ w₂ = w₁ := Sym2.mem_iff.mp hw
      exact (Or.resolve_left hw' (fun hv => hw₂.1 hv)).symm)] at hc'
    have hdn : (6 * n + 1) / 6 = n := by omega
    exact hc' ▸ hdn
  have hNf : ∀ v : Fin (6 * n + 1), ∀ i : Fin 6,
      Finset.card {w : Fin (6 * n + 1) | w ≠ v ∧ c (Sym2.mk v w) = i} = n := by
    intro v i




  have hseq : ∀ (σ : Fin 6 → Fin 6) (k : ℕ) (hk : k ≤ 5),
      (Finset.univ : Finset (Fin (k + 1) → Fin (6 * n + 1))).filter
        (fun g => Function.Injective g ∧
          ∀ j : Fin (k + 1), j.val < k → c (Sym2.mk (g j) (g (j + 1))) = σ (j.castLE (Nat.succ_le_succ hk)))
        |>.card ≥ (6 * n + 1) * ((Finset.range k).prod (fun i => n - i)) := by
    intro σ k hk
    induction k generalizing σ hk with
    | zero =>
      have heq : (Finset.univ : Finset (Fin 1 → Fin (6 * n + 1))).filter
          (fun g => Function.Injective g ∧
            ∀ j : Fin 1, j.val < 0 → c (Sym2.mk (g j) (g (j + 1))) = σ (j.castLE (Nat.succ_le_succ hk))) = Finset.univ := by
        ext g
        simp [Finset.mem_filter, Finset.mem_univ]
        constructor
        · intro h; exact h.1
        · intro _
          refine ⟨fun x y _ _ => Fin.ext (by omega), fun j _ => absurd j.isLt (by omega)⟩
      rw [heq]
      simp [Finset.card_univ, Fintype.card_fin]
    | succ k ih =>
      set F : Finset (Fin (k + 1) → Fin (6 * n + 1)) :=
        (Finset.univ : Finset (Fin (k + 1) → Fin (6 * n + 1))).filter
          (fun g => Function.Injective g ∧
            ∀ j : Fin (k + 1), j.val < k → c (Sym2.mk (g j) (g (j + 1))) = σ (j.castLE (Nat.succ_le_succ hk))) with hF
      set G : Finset (Fin (k + 2) → Fin (6 * n + 1)) :=
        (Finset.univ : Finset (Fin (k + 2) → Fin (6 * n + 1))).filter
          (fun g => Function.Injective g ∧
            ∀ j : Fin (k + 2), j.val < k + 1 → c (Sym2.mk (g j) (g (j + 1))) = σ ⟨j.val, by omega⟩) with hG
      have hex : ∀ g ∈ F, ∃ ws : Finset (Fin (6 * n + 1)), (n - k) ≤ ws.card ∧ ∀ w ∈ ws,
          w ∉ g '' Finset.univ ∧ c (Sym2.mk (g (Fin.last)) w) = σ (Fin.castLE (by omega) Fin.last) := by
        intro g _
        set cls : Finset (Fin (6 * n + 1)) := {w : Fin (6 * n + 1) |
          w ≠ g (Fin.last) ∧ c (Sym2.mk (g (Fin.last)) w) = σ (Fin.castLE (by omega) Fin.last)} with hcls
        have hclscard : cls.card = n := by rw [hcls]; exact hNf _ _
        have hsub : cls ∩ g '' Finset.univ ≤ (g '' Finset.univ).erase (g (Fin.last)) := by
          intro w hw
          obtain ⟨hwcls, hwimg⟩ := hw
          obtain ⟨j, hj, rfl⟩ := hwimg
          exact ⟨⟨j, hj, rfl⟩, hwcls.1⟩
        have hcarderase : ((g '' Finset.univ).erase (g (Fin.last))).card = k := by
          rw [Finset.card_erase_of_mem (a := g (Fin.last))
            (Finset.mem_image_of_mem g (Finset.mem_univ (Fin.last)))]
          rw [Finset.card_image_of_injective (s := Finset.univ) (f := g) g.injective,
            Finset.card_univ, Fintype.card_fin]
        have hcap : (cls ∩ g '' Finset.univ).card ≤ k :=
          le_trans (Finset.card_le_card hsub) hcarderase
        have hws : (cls \ g '' Finset.univ).card ≥ n - k := by
          have hext : cls \ g '' Finset.univ = cls \ (cls ∩ g '' Finset.univ) := by
            ext w
            simp [Finset.mem_sdiff, Finset.mem_inter]
          rw [hext, Finset.card_sdiff (Finset.inter_subset_left ..)]
          omega
        exact ⟨cls \ g '' Finset.univ, hws, by
          intro w hw
          exact ⟨Finset.mem_sdiff.mp hw.2, Finset.mem_sdiff.mp hw.1.2⟩⟩
      have hGge : F.card * (n - k) ≤ G.card := by
        have hext : (g : Fin (k + 1) → Fin (6 * n + 1)) → Fin (6 * n + 1) →
            Fin (k + 2) → Fin (6 * n + 1) :=
          fun g w i => if h : i = Fin.last then w else g (Fin.castLt i (by omega))
        set wsOf : (Fin (k + 1) → Fin (6 * n + 1)) → Finset (Fin (6 * n + 1)) :=
          fun g => if h : g ∈ F then (hex g h).choose else ∅ with hwsOf
        have hmem : ∀ g ∈ F, ∀ w ∈ wsOf g, hext g w ∈ G := by
          intro g hg w hw
          rw [hwsOf, if_pos rfl] at hw
          obtain ⟨hcard, hprops⟩ := hex g hg
          simp only [hG, Finset.mem_filter, Finset.mem_univ]
          constructor
          · intro j hj
            by_cases hje : j = Fin.last
            · exact absurd hj (by omega)
            · rw [hext, if_neg hje, hext]
              by_cases hjlast : j + 1 = Fin.last
              · rw [if_pos hjlast]
                have hlast : Fin.castLt j (by omega) = Fin.last := Fin.ext (by omega)
                rw [hlast]
                rw [show ⟨j.val, by omega⟩ = Fin.castLE (by omega) Fin.last from
                  Fin.ext (by simp; omega)]
                exact hprops w hw
              · rw [if_neg hjlast]
                have hcast : Fin.castLt (j + 1) (by omega) = Fin.castLt j (by omega) + 1 :=
                  Fin.ext (by omega)
                rw [hcast]
                rw [show ⟨j.val, by omega⟩ =
                  (Fin.castLt j (by omega)).castLE (Nat.succ_le_succ hk) from
                  Fin.ext (by simp; omega)]
                exact hg.2 (Fin.castLt j (by omega)) (by omega)
          · intro j₁ j₂ hxy
            have hwne : w ∉ g '' Finset.univ := (hex g hg).choose_spec w hw |>.1
            by_cases h₁ : j₁ = Fin.last
            · subst h₁
              by_cases h₂ : j₂ = Fin.last
              · exact Fin.ext (by omega)
              · rw [hext, if_pos rfl, hext, if_neg h₂] at hxy
                exact absurd ⟨Fin.castLt j₂ (by omega), Finset.mem_univ _,
                  hxy.symm⟩ hwne
            · by_cases h₂ : j₂ = Fin.last
              · subst h₂
                rw [hext, if_neg h₁, hext, if_pos rfl] at hxy
                exact absurd ⟨Fin.castLt j₁ (by omega), Finset.mem_univ _,
                  hxy.symm⟩ hwne
              · rw [hext, if_neg h₁, hext, if_neg h₂] at hxy
                have hcast : Fin.castLt j₁ (by omega) = Fin.castLt j₂ (by omega) :=
                  hg.1 _ _ hxy
                exact Fin.ext (by rw [hcast]; rfl)
        have hsubG : (⋃ g ∈ F, hext g '' wsOf g) ⊆ G := by
          intro h hh
          obtain ⟨g, hg, hh⟩ := Finset.mem_biUnion.mp hh
          exact hmem g hg hh
        have hdisj : ∀ g ∈ F, ∀ g' ∈ F, g ≠ g' →
            Disjoint (hext g '' wsOf g) (hext g' '' wsOf g') := by
          intro g _ g' _ hgg'
          rw [Finset.disjoint_left]
          intro h ⟨w, hw, rfl⟩ ⟨w', hw', rfl'⟩
          have hgg : g = g' := by
            funext j
            have hne : Fin.castSucc j ≠ Fin.last := by
              intro h
              have hv : j.val = k + 1 := by
                simp only [Fin.val_castSucc, Fin.val_last] at h
                exact h
              omega
            have h' := congrFun h (Fin.castSucc j)
            rw [hext, if_neg hne, hext, if_neg hne] at h'
            exact h'
          exact hgg hgg'
        have hcard : (⋃ g ∈ F, hext g '' wsOf g).card = ∑ g ∈ F, (wsOf g).card := by
          rw [Finset.card_biUnion]
          exact hdisj
        have hterm : ∀ g ∈ F, (n - k) ≤ (wsOf g).card := by
          intro g hg
          rw [hwsOf, if_pos hg]
          exact (hex g hg).choose_spec.1
        have hsum : F.card * (n - k) ≤ ∑ g ∈ F, (wsOf g).card := by
          have hconst : (∑ g ∈ F, (n - k)) = F.card * (n - k) := by simp
          calc ∑ g ∈ F, (n - k) ≤ ∑ g ∈ F, (wsOf g).card :=
              Finset.sum_le_sum (fun g hg => hterm g hg)
            _ := hconst.symm
        calc F.card * (n - k) ≤ ∑ g ∈ F, (wsOf g).card := hsum
          _ = (⋃ g ∈ F, hext g '' wsOf g).card := hcard.symm
          _ ≤ G.card := Finset.card_le_card hsubG
      calc G.card ≥ F.card * (n - k) := hGge.symm
        _ ≥ ((6 * n + 1) * ((Finset.range k).prod (fun i => n - i))) * (n - k) :=
          mul_le_mul (ih hk) le_rfl (by omega) (by omega)
        _ ≥ (6 * n + 1) * ((Finset.range (k + 1)).prod (fun i => n - i)) := by
          rw [Finset.prod_succ]
          exact mul_assoc _ _ _
      sorry
  sorry
