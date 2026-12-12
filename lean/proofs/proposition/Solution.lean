import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let M : CoxeterMatrix (Fin 1) := CoxeterMatrix.A 1
  let cs := M.toCoxeterSystem
  have emptyReduced : cs.IsReduced [] := by simp [CoxeterSystem.IsReduced]
  have reducedToOne (Q : List (Fin 1)) (hr : cs.IsReduced Q) (hp : cs.wordProd Q = 1) :
      Q = [] := by
    apply List.eq_nil_of_length_eq_zero
    simpa [hp] using hr.eq.symm
  have hM := h (Fin 1) M M.Group cs 1 1
    (by
      refine ⟨inferInstance, (fun _ _ => 2 : Matrix (Fin 1) (Fin 1) ℤ), ?_, ?_⟩
      · intro i
        rfl
      · intro i j hij
        exact (hij (Subsingleton.elim i j)).elim)
    (by
      exact ⟨[], emptyReduced, cs.wordProd_nil, [], rfl, cs.wordProd_nil⟩)
  have hd := hM (by
    refine ⟨0, Equiv.ofBijective (fun _ => ∅) ⟨?_, ?_⟩, ?_⟩
    · intro x y _
      apply Subtype.ext
      have hval (z : type_of% x) : z.val = (1 : M.Group) := by
        obtain ⟨Q, hr, hp, mask, hm, hv⟩ := z.2.2
        have hQ := reducedToOne Q hr hp
        subst Q
        have hm' : mask = [] := List.eq_nil_of_length_eq_zero hm
        subst mask
        exact hv.symm
      exact (hval x).trans (hval y).symm
    · intro t
      have ht : t = ∅ := Subsingleton.elim _ _
      exact ⟨⟨1, ⟨[], emptyReduced, cs.wordProd_nil, [], rfl, cs.wordProd_nil⟩,
        ⟨[], emptyReduced, cs.wordProd_nil, [], rfl, cs.wordProd_nil⟩⟩, ht.symm⟩
    · intro x y
      refine ⟨fun _ => Finset.Subset.rfl, fun _ => ?_⟩
      obtain ⟨Q, hr, hp, mask, hm, hv⟩ := y.2.2
      have hQ := reducedToOne Q hr hp
      subst Q
      have hy : y.val = 1 := by
        have hm' : mask = [] := List.eq_nil_of_length_eq_zero hm
        subst mask
        exact hv.symm
      convert x.2.2 using 1)
  rcases hd with ⟨i, hi, _⟩ | ⟨i, hi, _, _⟩
  all_goals
    obtain ⟨⟨Q, hr, hp, mask, hm, hv⟩, hne⟩ := hi
    have hQ := reducedToOne Q hr hp
    subst Q
    have hm' : mask = [] := List.eq_nil_of_length_eq_zero hm
    subst mask
    exact hne hv.symm
