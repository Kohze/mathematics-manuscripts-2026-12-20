import TransportAudit.GridDelta

noncomputable section
namespace TransportAudit.Grid

variable {I : Type} [DecidableEq I]

def times (f : Node I → ℤ) (c : Form I) : Form I :=
  fun L x => f x * c L x

def cup (f : I → Node I → ℤ) : List I → Form I
| [] => fun _ _ => 1
| i::L => delta 1 (times (f i) (cup f L))

lemma closed (f : I → Node I → ℤ) (L K : List I) (x : Node I) :
    delta 1 (cup f L) K x = 0 := by
  cases L with
  | nil =>
    simp only [cup]
    induction K with
    | nil => rfl
    | cons j K ih =>
      rw [delta, show face (fun (_ : List I) (_ : Node I) => (1 : ℤ)) j =
                    (fun _ _ => 1) from rfl, ih]
      ring
  | cons i L => exact delta_sq _ _ _ _

lemma varying_edge (n : ℕ) (g : Node I → ℤ) (c : Form I)
    (K : List I) (x : Node I) (nd : K.Nodup)
    (h : delta n (times g c) K x ≠ g x * delta n c K x) :
    ∃ i ∈ K, ∃ M : List I, M ⊆ K ∧ M.Nodup ∧ i ∉ M ∧
        g (step x i n) ≠ g x ∧ c M (step x i n) ≠ 0 := by
  induction K generalizing c with
  | nil => simp [delta] at h
  | cons j K ih =>
    obtain ⟨hj,hK⟩ := List.nodup_cons.mp nd
    by_cases h' : delta n (times g (face c j)) K x = g x * delta n (face c j) K x
    · refine ⟨j,by simp,K,List.subset_cons_of_subset _ (List.Subset.refl _),hK,hj,?_,?_⟩
      · intro e
        apply h
        rw [delta, delta, show face (times g c) j = times g (face c j) from rfl,h']
        unfold times
        rw [e]
        ring
      · intro e
        apply h
        rw [delta, delta, show face (times g c) j = times g (face c j) from rfl,h']
        unfold times
        rw [e]
        ring
    · obtain ⟨i,hi,M,hs,hm,hn,he,hc⟩ := ih (face c j) hK h'
      have hn' : i ≠ j := by rintro rfl; contradiction
      exact ⟨i,List.mem_cons_of_mem j hi,j::M,List.cons_subset_cons _ hs,
        List.nodup_cons.mpr ⟨fun h => hj (hs h),hm⟩,by simp [hn',hn],he,hc⟩

def vertex (x : Node I) (K : List I) (y : Node I) : Prop :=
  ∀ i, y i = x i ∨ (i ∈ K ∧ y i = x i + 1)

lemma child_vertex {x y : Node I} {K M : List I} {i : I} (hi : i ∈ K)
    (hm : M ⊆ K) (hn : i ∉ M) (h : vertex (step x i 1) M y) : vertex x K y := by
  intro j
  have hj := h j
  by_cases e : j = i
  · subst j
    simp [step, hn] at hj
    exact .inr ⟨hi,hj⟩
  · simp [step,e] at hj
    exact hj.imp_right (fun hk => ⟨hm hk.1,hk.2⟩)

theorem varies (f : I → Node I → ℤ) (L K : List I) (x : Node I)
    (nd : K.Nodup) (h : cup f L K x ≠ 0) :
    ∀ j ∈ L, ∃ y z, vertex x K y ∧ vertex x K z ∧ f j y ≠ f j z := by
  induction L generalizing K x with
  | nil => simp
  | cons i L ih =>
    have hv : delta 1 (times (f i) (cup f L)) K x ≠ f i x * delta 1 (cup f L) K x := by
      rw [closed, mul_zero]
      exact h
    obtain ⟨l,hl,M,hs,hm,hn,he,hc⟩ := varying_edge _ _ _ _ _ nd hv
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · refine ⟨step x l 1,x,?_,fun _ => .inl rfl,he⟩
      exact child_vertex hl hs hn (fun _ => .inl rfl)
    · obtain ⟨y,z,hy,hz,hf⟩ := ih M _ hm hc j hj
      exact ⟨y,z,child_vertex hl hs hn hy,child_vertex hl hs hn hz,hf⟩

end TransportAudit.Grid
