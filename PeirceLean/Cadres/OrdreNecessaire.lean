import PeirceLean.Cadres.LoiReguliere

/-!
  La règle générale donne l'ordre, et la perfection donne l'anneau. Enquête E018.

  Peirce, 1902 (CP 6.172) : « Continuity is nothing but perfect generality of a law of
  relationship. » En 1898 (RLT 248-250), il a traité à la main le cas d'une relation à deux places.
  Ce fichier traite le cas de relations quelconques, en nombre quelconque, chacune avec un nombre
  fini de places.

  Ce qu'il démontre, pour toute loi qui admet une infinité de marques :
  - si la loi est régulière (elle dit la même chose de deux groupes d'autant de marques), alors à
    tout stade on peut ranger les marques en ligne de sorte que toutes les relations de la loi se
    lisent sur ce rang : deux suites de marques rangées de la même façon ont les mêmes relations ;
  - si, de plus, aucune marque n'est d'exception dans son groupe, on peut les disposer sur un anneau
    de sorte que toutes les relations se lisent sur cet anneau.

  Ni la ligne ni l'anneau ne sont donc supposés. Ils viennent de ce qu'on exige de la loi.

  Ces résultats de mathématiques sont connus. Le premier est attribué à Roland Fraïssé pour un
  nombre fini de relations, et à Maurice Pouzet (1981) dans le cas général. Le second se rattache
  aux travaux de Claude Frasnay (1965) et de Peter Cameron (1976). Nous les connaissons par des
  articles récents et n'avons pas lu les originaux. Les démonstrations de ce fichier sont refaites à
  partir du théorème de Ramsey et de celui d'Erdős et Szekeres. Ce qui est à nous, c'est leur emploi
  pour lire Peirce.
-/

namespace LoiGenerale

variable {K : Type} {a : K → Type}

/-! ### Choisir une suite de marques toutes pareilles (Ramsey) -/

/-- Un ultrafiltre tranche toute question : presque partout, A vaut comme il vaut à la limite. -/
theorem tranche {X : Type} (U : Ultrafilter X) (A : X → Prop) :
    ∀ᶠ i in (U : Filter X), (A i ↔ ∀ᶠ j in (U : Filter X), A j) := by
  by_cases h : ∀ᶠ j in (U : Filter X), A j
  · exact h.mono fun i hi => ⟨fun _ => h, fun _ => hi⟩
  · exact (Ultrafilter.eventually_not.mpr h).mono fun i hi =>
      ⟨fun h' => absurd h' hi, fun h' => absurd h' h⟩

section Ramsey

variable {E : Type}

/-- Ce que vaut F quand on complète la liste s par n membres pris presque partout. -/
def limite (U : Ultrafilter E) (F : List E → Prop) : ℕ → List E → Prop
  | 0, s => F s
  | n + 1, s => ∀ᶠ x in (U : Filter E), limite U F n (s ++ [x])

theorem limite_stable (U : Ultrafilter E) (F : List E → Prop) (n : ℕ) (s : List E) :
    ∀ᶠ x in (U : Filter E), (limite U F n (s ++ [x]) ↔ limite U F (n + 1) s) :=
  tranche U fun x => limite U F n (s ++ [x])

/-- Le théorème de Ramsey, pour un nombre fini de questions G i, chacune posée à d i membres. Dans
une collection infinie, on trouve une suite de membres différents où la réponse à chaque question ne
dépend pas des membres choisis, pourvu qu'on les prenne dans l'ordre. -/
theorem suite_uniforme [Infinite E] {ι : Type} [Finite ι] (d : ι → ℕ)
    (G : ∀ i, (Fin (d i) → E) → Prop) :
    ∃ b : ℕ → E, Function.Injective b ∧ ∀ i (l l' : Fin (d i) → ℕ), StrictMono l →
      StrictMono l' → (G i (b ∘ l) ↔ G i (b ∘ l')) := by
  classical
  let U : Ultrafilter E := Filter.hyperfilter E
  let F : ι → List E → Prop := fun i s => ∀ x : Fin (d i) → E, List.ofFn x = s → G i x
  have pas : ∀ P : Finset E, ∃ x, x ∉ P ∧ ∀ i (s : List E), (∀ y ∈ s, y ∈ P) →
      s.length < d i → (limite U (F i) (d i - (s.length + 1)) (s ++ [x]) ↔
        limite U (F i) (d i - s.length) s) := by
    intro P
    have h1 : ∀ᶠ x in (U : Filter E), x ∉ P :=
      P.eventually_cofinite_notMem.filter_mono Filter.hyperfilter_le_cofinite
    have h2 : ∀ᶠ x in (U : Filter E), ∀ i, ∀ s ∈ {s : List E | (∀ y ∈ s, y ∈ P) ∧ s.length < d i},
        (limite U (F i) (d i - (s.length + 1)) (s ++ [x]) ↔
          limite U (F i) (d i - s.length) s) := by
      refine Filter.eventually_all.mpr fun i => (Filter.eventually_all_finite ?_).mpr ?_
      · refine ((List.finite_length_lt {y // y ∈ P} (d i)).image
          (List.map Subtype.val)).subset ?_
        rintro s ⟨hs, hl⟩
        lift s to List {y // y ∈ P} using hs
        exact ⟨s, by simpa using hl, rfl⟩
      · rintro s ⟨_, hl⟩
        have h := limite_stable U (F i) (d i - (s.length + 1)) s
        have e : d i - (s.length + 1) + 1 = d i - s.length := by omega
        rwa [e] at h
    obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
    exact ⟨x, hx1, fun i s hs hl => hx2 i s ⟨hs, hl⟩⟩
  choose suiv hsuiv using pas
  let P : ℕ → Finset E := fun n =>
    Nat.rec (motive := fun _ => Finset E) ∅ (fun _ Q => insert (suiv Q) Q) n
  let b : ℕ → E := fun n => suiv (P n)
  have hP : ∀ n m, m < n → b m ∈ P n := by
    intro n
    induction n with
    | zero => exact fun m h => absurd h (Nat.not_lt_zero m)
    | succ n ih =>
      intro m h
      have e : P (n + 1) = insert (b n) (P n) := rfl
      rw [e]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Finset.mem_insert_of_mem (ih m h)
      · rw [h]
        exact Finset.mem_insert_self _ _
  have hinj : Function.Injective b := by
    have h : ∀ m n, m < n → b m ≠ b n := by
      intro m n h e
      have h1 := hP n m h
      rw [e] at h1
      exact (hsuiv (P n)).1 h1
    intro m n e
    rcases Nat.lt_trichotomy m n with h' | h' | h'
    · exact absurd e (h m n h')
    · exact h'
    · exact absurd e.symm (h n m h')
  have hom : ∀ i (l : List ℕ), l.Pairwise (· < ·) → l.length ≤ d i →
      (limite U (F i) (d i - l.length) (l.map b) ↔ limite U (F i) (d i) []) := by
    intro i l
    induction l using List.reverseRecOn with
    | nil => exact fun _ _ => Iff.rfl
    | append_singleton l n ih =>
      intro hl hd
      rw [List.length_append, List.length_singleton] at hd
      rw [List.pairwise_append] at hl
      have h1 := ih hl.1 (by omega)
      have h2 := (hsuiv (P n)).2 i (l.map b) (fun y hy => by
        obtain ⟨m, hm, e⟩ := List.mem_map.mp hy
        rw [← e]
        exact hP n m (hl.2.2 m hm n (List.mem_singleton_self n)))
        (by rw [List.length_map]; omega)
      rw [List.length_map] at h2
      rw [List.map_append, List.length_append, List.length_singleton]
      exact h2.trans h1
  have fin : ∀ i (l : Fin (d i) → ℕ), StrictMono l →
      (G i (b ∘ l) ↔ limite U (F i) (d i) []) := by
    intro i l hl
    have h := hom i (List.ofFn l) (List.pairwise_ofFn.mpr fun _ _ h => hl h)
      (by rw [List.length_ofFn])
    rw [List.length_ofFn, Nat.sub_self, List.map_ofFn] at h
    have h' : (∀ x : Fin (d i) → E, List.ofFn x = List.ofFn (b ∘ l) → G i x) ↔
        limite U (F i) (d i) [] := h
    refine Iff.trans ⟨fun h1 x hx => ?_, fun h1 => h1 _ rfl⟩ h'
    rw [List.ofFn_injective hx]
    exact h1
  exact ⟨b, hinj, fun i l l' h h' => (fin i l h).trans (fin i l' h').symm⟩

end Ramsey

/-! ### Une loi régulière se lit sur un rang -/

/-- La relation k se lit sur la ligne des nombres : elle ne dépend que de l'ordre des membres. -/
def LitLigne (D : Relations a ℕ) (k : K) : Prop :=
  ∀ u w : a k → ℕ, (∀ p q, u p < u q ↔ w p < w q) → (D k u ↔ D k w)

/-- Toute loi qui admet une infinité de marques admet un stade fait des nombres entiers, où des
relations données, en nombre fini, se lisent sur la ligne. -/
theorem serie_uniforme (L : Loi a) (hf : ∀ k, Finite (a k)) {E : Type} [Infinite E]
    {rE : Relations a E} (hE : L.admet E rE) (Q : Finset K) :
    ∃ D : Relations a ℕ, L.admet ℕ D ∧ ∀ k ∈ Q, LitLigne D k := by
  classical
  let ι : Type := Σ k : {k // k ∈ Q}, Σ d : Fin (Nat.card (a k.1) + 1), (a k.1 → Fin d)
  have : Finite ι := by
    have := hf
    infer_instance
  obtain ⟨b, hb, hG⟩ := suite_uniforme (E := E) (ι := ι) (fun i => i.2.1)
    (fun i x => rE i.1.1 (x ∘ i.2.2))
  refine ⟨restreintes rE b, L.parties (Passage.partie rE hb) hE, ?_⟩
  intro k hk u w h
  have := hf k
  have : Fintype (a k) := Fintype.ofFinite (a k)
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = Finset.univ.image u := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin I.card ↪o ℕ, l = I.orderEmbOfFin rfl := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ I ↔ ∃ p, u p = x := by
    intro x
    rw [hI]
    simp
  have h1 : ∀ j : Fin I.card, ∃ p, u p = l j := by
    intro j
    refine (hmem _).mp ?_
    rw [hl]
    exact I.orderEmbOfFin_mem rfl j
  have h2 : ∀ p, ∃ j : Fin I.card, l j = u p := by
    intro p
    have h3 : u p ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((hmem _).mpr ⟨p, rfl⟩)
    rw [hl]
    exact h3
  choose c hc using h1
  choose q hq using h2
  have hcard : I.card < Nat.card (a k) + 1 := by
    have h3 : (Finset.univ.image u).card ≤ (Finset.univ : Finset (a k)).card :=
      Finset.card_image_le
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← hI] at h3
    omega
  have e1 : u = (fun j => l j) ∘ q := funext fun p => (hq p).symm
  have e2 : w = (fun j => w (c j)) ∘ q := by
    funext p
    change w p = w (c (q p))
    have h3 : u p = u (c (q p)) := by rw [hc, hq]
    have h4 := h p (c (q p))
    have h5 := h (c (q p)) p
    omega
  have m1 : StrictMono fun j => l j := l.strictMono
  have m2 : StrictMono fun j => w (c j) := by
    intro i j hij
    change w (c i) < w (c j)
    rw [← h, hc, hc]
    exact m1 hij
  have h6 : rE k ((b ∘ fun j => l j) ∘ q) ↔ rE k ((b ∘ fun j => w (c j)) ∘ q) :=
    hG ⟨⟨k, hk⟩, ⟨I.card, hcard⟩, q⟩ _ _ m1 m2
  have f1 : b ∘ u = (b ∘ fun j => l j) ∘ q := by
    rw [Function.comp_assoc, ← e1]
  have f2 : b ∘ w = (b ∘ fun j => w (c j)) ∘ q := by
    rw [Function.comp_assoc, ← e2]
  change rE k (b ∘ u) ↔ rE k (b ∘ w)
  rw [f1, f2]
  exact h6

/-- Si la loi est régulière, tout groupe fini se range parmi les nombres. -/
theorem se_range {L : Loi a} (hL : Reguliere L) {D : Relations a ℕ}
    (hD : L.admet ℕ D) {S : Type} [Finite S] {r : Relations a S} (hS : L.admet S r) :
    Nonempty (Passage r D) := by
  have i : Passage (restreintes D (Fin.val : Fin (Nat.card S) → ℕ)) D :=
    Passage.partie D Fin.val_injective
  obtain ⟨f⟩ := hL S (Fin (Nat.card S)) r (restreintes D Fin.val) hS (L.parties i hD)
    inferInstance ⟨Finite.equivFin S⟩
  exact ⟨f.puis i⟩

/-- Et tout stade, fini ou non, s'approche par de tels rangs. -/
theorem rangs_successifs {L : Loi a} (hL : Reguliere L) {D : Finset K → Relations a ℕ}
    (hD : ∀ Q, L.admet ℕ (D Q)) {S : Type} {r : Relations a S} (hS : L.admet S r) :
    ∃ (U : Ultrafilter (Finset S × Finset K)) (J : Finset S × Finset K → S → ℕ),
      (∀ x y, x ≠ y → ∀ᶠ i in (U : Filter (Finset S × Finset K)), J i x ≠ J i y) ∧
      (∀ k, ∀ᶠ i in (U : Filter (Finset S × Finset K)), k ∈ i.2) ∧
      ∀ k, Finite (a k) → ∀ v : a k → S,
        ∀ᶠ i in (U : Filter (Finset S × Finset K)), (r k v ↔ D i.2 k (J i ∘ v)) := by
  classical
  have h1 : ∀ i : Finset S × Finset K,
      Nonempty (Passage (restreintes r (Subtype.val : {x // x ∈ i.1} → S)) (D i.2)) := fun i =>
    se_range hL (hD i.2) (L.parties (Passage.partie r Subtype.val_injective) hS)
  let f := fun i => Classical.choice (h1 i)
  let J : Finset S × Finset K → S → ℕ := fun i x =>
    if h : x ∈ i.1 then (f i).vers ⟨x, h⟩ else 0
  have hJ : ∀ i x (h : x ∈ i.1), J i x = (f i).vers ⟨x, h⟩ := fun i x h => dite_eq_left h
  let U : Ultrafilter (Finset S × Finset K) := Ultrafilter.of Filter.atTop
  have ev : ∀ j : Finset S × Finset K, ∀ᶠ i in (U : Filter (Finset S × Finset K)), j ≤ i :=
    fun j => (Filter.eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  have ev1 : ∀ s : Finset S, ∀ᶠ i in (U : Filter (Finset S × Finset K)), s ⊆ i.1 := fun s =>
    (ev (s, ∅)).mono fun i hi => (Prod.le_def.mp hi).1
  have ev2 : ∀ s : Finset K, ∀ᶠ i in (U : Filter (Finset S × Finset K)), s ⊆ i.2 := fun s =>
    (ev (∅, s)).mono fun i hi => (Prod.le_def.mp hi).2
  refine ⟨U, J, fun x y hxy => ?_, fun k => ?_, fun k hk v => ?_⟩
  · refine (ev1 {x, y}).mono fun i hi => ?_
    have hx : x ∈ i.1 := hi (Finset.mem_insert_self x {y})
    have hy : y ∈ i.1 := hi (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rw [hJ i x hx, hJ i y hy]
    exact fun e => hxy (congrArg Subtype.val ((f i).distinct e))
  · exact (ev2 {k}).mono fun i hi => hi (Finset.mem_singleton_self k)
  · refine (ev1 (Set.finite_range v).toFinset).mono fun i hi => ?_
    have hv : ∀ p, v p ∈ i.1 := fun p => hi ((Set.finite_range v).mem_toFinset.mpr ⟨p, rfl⟩)
    have e : J i ∘ v = (f i).vers ∘ fun p => (⟨v p, hv p⟩ : {x // x ∈ i.1}) :=
      funext fun p => hJ i (v p) (hv p)
    rw [e]
    exact (f i).garde k fun p => ⟨v p, hv p⟩

/-- Théorème attribué à Fraïssé et à Pouzet, énoncé pour une loi. Si la loi est régulière et admet
une infinité de marques, alors, à tout stade, on peut ranger les marques en ligne de sorte que
toutes les relations se lisent sur ce rang. -/
theorem reguliere_en_ligne {L : Loi a} (hL : Reguliere L) (hf : ∀ k, Finite (a k))
    {E : Type} [Infinite E] {rE : Relations a E} (hE : L.admet E rE) {S : Type}
    {r : Relations a S} (hS : L.admet S r) :
    ∃ ρ : Relations (fun _ : Unit => Bool) S, ligne.admet S ρ ∧ ∀ k (v w : a k → S),
      (∀ p q, ρ () (paire (v p) (v q)) ↔ ρ () (paire (w p) (w q))) → (r k v ↔ r k w) := by
  choose D hD lit using serie_uniforme L hf hE
  obtain ⟨U, J, h1, h2, h3⟩ := rangs_successifs hL hD hS
  refine ⟨fun _ t => ∀ᶠ i in (U : Filter (Finset S × Finset K)), J i (t false) < J i (t true),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x h
    have h' : ∀ᶠ i in (U : Filter (Finset S × Finset K)), J i x < J i x := h
    obtain ⟨i, hi⟩ := h'.exists
    exact lt_irrefl _ hi
  · intro x y z h h'
    have k1 : ∀ᶠ i in (U : Filter (Finset S × Finset K)), J i x < J i y := h
    have k2 : ∀ᶠ i in (U : Filter (Finset S × Finset K)), J i y < J i z := h'
    exact (k1.and k2).mono fun i hi => lt_trans hi.1 hi.2
  · intro x y
    by_cases e : x = y
    · exact Or.inr (Or.inl e)
    · have h : ∀ᶠ i in (U : Filter (Finset S × Finset K)), J i x < J i y ∨ J i y < J i x :=
        (h1 x y e).mono fun i hi => lt_or_gt_of_ne hi
      rcases Ultrafilter.eventually_or.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · intro k v w hvw
    have := hf k
    have lire : ∀ t : a k → S, ∀ᶠ i in (U : Filter (Finset S × Finset K)), ∀ p q,
        (J i (t p) < J i (t q) ↔
          ∀ᶠ j in (U : Filter (Finset S × Finset K)), J j (t p) < J j (t q)) := fun t =>
      Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q =>
        tranche U fun i => J i (t p) < J i (t q)
    obtain ⟨i, b1, b2, b3, b4, b5⟩ := ((lire v).and ((lire w).and ((h2 k).and
      ((h3 k (hf k) v).and (h3 k (hf k) w))))).exists
    exact b4.trans ((lit i.2 k b3 _ _ fun p q =>
      (b1 p q).trans ((hvw p q).trans (b2 p q).symm)).trans b5.symm)

/-! ### Une suite où tout monte, ou bien tout descend (Erdős et Szekeres) -/

/-- Dans une partie assez grande des nombres, toute fonction qui ne répète aucune valeur monte sur p
membres, ou descend sur q membres. -/
theorem erdos_szekeres : ∀ p q : ℕ, ∃ N, ∀ (f : ℕ → ℕ) (A : Finset ℕ), N ≤ A.card →
    Set.InjOn f A → (∃ B ⊆ A, p ≤ B.card ∧ StrictMonoOn f B) ∨
      ∃ B ⊆ A, q ≤ B.card ∧ StrictAntiOn f B := by
  intro p
  induction p with
  | zero =>
    exact fun q => ⟨0, fun f A _ _ => Or.inl ⟨∅, Finset.empty_subset A, Nat.zero_le _,
      fun x hx => absurd (Finset.mem_coe.mp hx) (Finset.notMem_empty x)⟩⟩
  | succ p ihp =>
    intro q
    induction q with
    | zero =>
      exact ⟨0, fun f A _ _ => Or.inr ⟨∅, Finset.empty_subset A, Nat.zero_le _,
        fun x hx => absurd (Finset.mem_coe.mp hx) (Finset.notMem_empty x)⟩⟩
    | succ q ihq =>
      obtain ⟨N1, h1⟩ := ihp (q + 1)
      obtain ⟨N2, h2⟩ := ihq
      refine ⟨N1 + N2 + 1, fun f A hA hf => ?_⟩
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx, hmin⟩ : ∃ x ∈ A, ∀ y ∈ A, x ≤ y :=
        ⟨A.min' hne, A.min'_mem hne, fun y hy => A.min'_le y hy⟩
      have hc : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hx
      have hsub : ∀ y ∈ A.erase x, y ∈ A := fun y hy => Finset.mem_of_mem_erase hy
      have hlt : ∀ y ∈ A.erase x, x < y := fun y hy =>
        lt_of_le_of_ne (hmin y (hsub y hy)) (Ne.symm (Finset.ne_of_mem_erase hy))
      have hcard := Finset.card_filter_add_card_filter_not (s := A.erase x) fun y => f x < f y
      have hou : N1 ≤ ((A.erase x).filter fun y => f x < f y).card ∨
          N2 ≤ ((A.erase x).filter fun y => ¬ f x < f y).card := by omega
      rcases hou with h | h
      · have sub : ((A.erase x).filter fun y => f x < f y) ⊆ A := fun y hy =>
          hsub y (Finset.mem_filter.mp hy).1
        rcases h1 f _ h (hf.mono (Finset.coe_subset.mpr sub)) with
          ⟨B, hB, hp, hm⟩ | ⟨B, hB, hq, ha⟩
        · have hxB : x ∉ B := fun h' =>
            Finset.ne_of_mem_erase (Finset.mem_filter.mp (hB h')).1 rfl
          refine Or.inl ⟨insert x B, Finset.insert_subset hx (hB.trans sub), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hxB]
            omega
          · intro y hy z hz hyz
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with e | hy'
            · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with e' | hz'
              · rw [e, e'] at hyz
                exact absurd hyz (lt_irrefl _)
              · rw [e]
                exact (Finset.mem_filter.mp (hB hz')).2
            · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with e' | hz'
              · rw [e'] at hyz
                exact absurd hyz (not_lt.mpr (hlt y (Finset.mem_filter.mp (hB hy')).1).le)
              · exact hm (Finset.mem_coe.mpr hy') (Finset.mem_coe.mpr hz') hyz
        · exact Or.inr ⟨B, hB.trans sub, hq, ha⟩
      · have sub : ((A.erase x).filter fun y => ¬ f x < f y) ⊆ A := fun y hy =>
          hsub y (Finset.mem_filter.mp hy).1
        rcases h2 f _ h (hf.mono (Finset.coe_subset.mpr sub)) with
          ⟨B, hB, hp, hm⟩ | ⟨B, hB, hq, ha⟩
        · exact Or.inl ⟨B, hB.trans sub, hp, hm⟩
        · have hxB : x ∉ B := fun h' =>
            Finset.ne_of_mem_erase (Finset.mem_filter.mp (hB h')).1 rfl
          have bas : ∀ y ∈ B, f y < f x := by
            intro y hy
            have hy' := Finset.mem_filter.mp (hB hy)
            refine lt_of_le_of_ne (not_lt.mp hy'.2) fun e => ?_
            exact Finset.ne_of_mem_erase hy'.1
              (hf (Finset.mem_coe.mpr (hsub y hy'.1)) (Finset.mem_coe.mpr hx) e)
          refine Or.inr ⟨insert x B, Finset.insert_subset hx (hB.trans sub), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hxB]
            omega
          · intro y hy z hz hyz
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with e | hy'
            · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with e' | hz'
              · rw [e, e'] at hyz
                exact absurd hyz (lt_irrefl _)
              · rw [e]
                exact bas z hz'
            · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with e' | hz'
              · rw [e'] at hyz
                exact absurd hyz (not_lt.mpr (hlt y (Finset.mem_filter.mp (hB hy')).1).le)
              · exact ha (Finset.mem_coe.mpr hy') (Finset.mem_coe.mpr hz') hyz

/-- Toute suite finie de nombres se recopie, dans le même ordre, à l'intérieur d'une partie assez
grande. -/
theorem placer {P : Type} [Finite P] (u : P → ℕ) (A : Finset ℕ) (h : Nat.card P ≤ A.card) :
    ∃ v : P → ℕ, (∀ p, v p ∈ A) ∧ ∀ p q, v p < v q ↔ u p < u q := by
  classical
  have : Fintype P := Fintype.ofFinite P
  let I : Finset ℕ := Finset.univ.image u
  have hI : I.card ≤ A.card := by
    refine le_trans Finset.card_image_le ?_
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hu : ∀ p, u p ∈ I := fun p => Finset.mem_image_of_mem u (Finset.mem_univ p)
  let i := (I.orderIsoOfFin rfl).symm
  let j := A.orderEmbOfCardLe hI
  refine ⟨fun p => j (i ⟨u p, hu p⟩), fun p => A.orderEmbOfCardLe_mem hI _, fun p q => ?_⟩
  change j (i ⟨u p, hu p⟩) < j (i ⟨u q, hu q⟩) ↔ u p < u q
  rw [j.lt_iff_lt, i.lt_iff_lt]
  exact Iff.rfl

/-! ### Une loi parfaite se lit sur un anneau -/

/-- Une propriété Φ des suites de nombres ne dépend que de l'ordre. On suppose que, si loin qu'on
aille, on peut toujours porter un nombre choisi au premier rang sans que Φ change. Alors Φ ne change
pas quand le plus petit membre passe au bout et devient le plus grand. -/
theorem tourne_un {P : Type} [Finite P] {Φ : (P → ℕ) → Prop}
    (hΦ : ∀ u w : P → ℕ, (∀ p q, u p < u q ↔ w p < w q) → (Φ u ↔ Φ w))
    (hg : ∀ N c : ℕ, c < N → ∃ g : ℕ → ℕ, g c = 0 ∧
      (∀ i j, i < N → j < N → g i = g j → i = j) ∧
      ∀ v : P → ℕ, (∀ p, v p < N) → (Φ v ↔ Φ fun p => g (v p)))
    (u w : P → ℕ) (m M : ℕ) (hw : ∀ p, (u p = m ∧ w p = M) ∨ (m < u p ∧ u p < M ∧ w p = u p)) :
    Φ u ↔ Φ w := by
  obtain ⟨n, hn⟩ := erdos_szekeres (Nat.card P + 1) (Nat.card P + 1)
  obtain ⟨g, h0, hinj, hgΦ⟩ := hg (n + n + 1) n (by omega)
  have pos : ∀ i, i < n + n + 1 → i ≠ n → 0 < g i := fun i hi hne => by
    rcases Nat.eq_zero_or_pos (g i) with h | h
    · exact absurd (hinj i n hi (by omega) (h.trans h0.symm)) hne
    · exact h
  have injOn : ∀ A : Finset ℕ, (∀ i ∈ A, i < n + n + 1) → Set.InjOn g A := fun A hA i hi j hj e =>
    hinj i j (hA i (Finset.mem_coe.mp hi)) (hA j (Finset.mem_coe.mp hj)) e
  have cA := hn g (Finset.range n) (by rw [Finset.card_range]) (injOn _ fun i hi => by
    have := Finset.mem_range.mp hi
    omega)
  have cB := hn g (Finset.Ioo n (n + n + 1)) (by rw [Nat.card_Ioo]; omega)
    (injOn _ fun i hi => (Finset.mem_Ioo.mp hi).2)
  -- une suite où les membres les plus petits de u sont placés à part, en e
  have apart : ∀ (e : ℕ) (v0 : P → ℕ), ∃ v : P → ℕ,
      ∀ p, (u p = m ∧ v p = e) ∨ (u p ≠ m ∧ v p = v0 p) := by
    intro e v0
    classical
    refine ⟨fun p => if u p = m then e else v0 p, fun p => ?_⟩
    by_cases h : u p = m
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right h⟩
  rcases cA with ⟨A, hA, hAc, hAm⟩ | ⟨A, hA, hAc, hAa⟩
  · -- g monte sur A : on place le plus grand membre au milieu, les autres au-dessous
    obtain ⟨v0, hv0, ht⟩ := placer w A (by omega)
    obtain ⟨v, hv⟩ := apart n v0
    have b0 : ∀ p, v0 p < n := fun p => Finset.mem_range.mp (hA (hv0 p))
    have hvN : ∀ p, v p < n + n + 1 := fun p => by
      have := hv p
      have := b0 p
      omega
    have k1 : Φ w ↔ Φ v := hΦ w v fun p q => by
      have := hw p
      have := hw q
      have := hv p
      have := hv q
      have := b0 p
      have := b0 q
      have := ht p q
      omega
    have k2 : (Φ fun p => g (v p)) ↔ Φ u := hΦ _ u fun p q => by
      have t := ht p q
      have t' := hAm.lt_iff_lt (Finset.mem_coe.mpr (hv0 p)) (Finset.mem_coe.mpr (hv0 q))
      have p1 := pos (v0 p) (by have := b0 p; omega) (b0 p).ne
      have p2 := pos (v0 q) (by have := b0 q; omega) (b0 q).ne
      have w1 := hw p
      have w2 := hw q
      rcases hv p with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hv q with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        rw [a2, b2] <;> omega
    exact (k1.trans ((hgΦ v hvN).trans k2)).symm
  · rcases cB with ⟨B, hB, hBc, hBm⟩ | ⟨B, hB, hBc, hBa⟩
    · -- g descend sur A et monte sur B
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a0, ha0, hamin⟩ : ∃ x ∈ A, ∀ y ∈ A, x ≤ y :=
        ⟨A.min' hAne, A.min'_mem hAne, fun y hy => A.min'_le y hy⟩
      obtain ⟨b1, hb1, hbmax⟩ : ∃ x ∈ B, ∀ y ∈ B, y ≤ x :=
        ⟨B.max' hBne, B.max'_mem hBne, fun y hy => B.le_max' y hy⟩
      have ha0n : a0 < n := Finset.mem_range.mp (hA ha0)
      have hb1n := Finset.mem_Ioo.mp (hB hb1)
      by_cases hcmp : g b1 < g a0
      · -- le plus petit va au plus haut
        obtain ⟨v1, hv1, ht⟩ := placer u B (by omega)
        obtain ⟨v, hv⟩ := apart a0 v1
        have b0 : ∀ p, n < v1 p ∧ v1 p < n + n + 1 := fun p => Finset.mem_Ioo.mp (hB (hv1 p))
        have hvN : ∀ p, v p < n + n + 1 := fun p => by
          have := hv p
          have := b0 p
          omega
        have k1 : Φ u ↔ Φ v := hΦ u v fun p q => by
          have := hw p
          have := hw q
          have := hv p
          have := hv q
          have := b0 p
          have := b0 q
          have := ht p q
          omega
        have k2 : (Φ fun p => g (v p)) ↔ Φ w := hΦ _ w fun p q => by
          have t := ht p q
          have t' := hBm.lt_iff_lt (Finset.mem_coe.mpr (hv1 p)) (Finset.mem_coe.mpr (hv1 q))
          have p1 := hBm.lt_iff_lt (Finset.mem_coe.mpr hb1) (Finset.mem_coe.mpr (hv1 p))
          have p2 := hBm.lt_iff_lt (Finset.mem_coe.mpr hb1) (Finset.mem_coe.mpr (hv1 q))
          have q1 := hbmax _ (hv1 p)
          have q2 := hbmax _ (hv1 q)
          have w1 := hw p
          have w2 := hw q
          rcases hv p with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hv q with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
            rw [a2, b2] <;> omega
        exact k1.trans ((hgΦ v hvN).trans k2)
      · -- le plus grand reste, les autres se renversent
        have hne : g a0 ≠ g b1 := fun e => by
          have := hinj a0 b1 (by omega) (by omega) e
          omega
        obtain ⟨v0, hv0, ht0⟩ := placer u A (by omega)
        obtain ⟨v1, hv1, ht1⟩ := placer w A (by omega)
        obtain ⟨v, hv⟩ := apart b1 v1
        have b0 : ∀ p, v0 p < n + n + 1 := fun p => by
          have := Finset.mem_range.mp (hA (hv0 p))
          omega
        have b2 : ∀ p, v1 p < n := fun p => Finset.mem_range.mp (hA (hv1 p))
        have hvN : ∀ p, v p < n + n + 1 := fun p => by
          have := hv p
          have := b2 p
          omega
        have k1 : Φ u ↔ Φ v0 := hΦ u v0 fun p q => (ht0 p q).symm
        have k2 : Φ w ↔ Φ v := hΦ w v fun p q => by
          have := hw p
          have := hw q
          have := hv p
          have := hv q
          have := b2 p
          have := b2 q
          have := ht1 p q
          omega
        have k3 : (Φ fun p => g (v0 p)) ↔ Φ fun p => g (v p) := hΦ _ _ fun p q => by
          have t0 := ht0 q p
          have t1 := ht1 q p
          have s0 := hAa.lt_iff_gt (Finset.mem_coe.mpr (hv0 p)) (Finset.mem_coe.mpr (hv0 q))
          have s1 := hAa.lt_iff_gt (Finset.mem_coe.mpr (hv1 p)) (Finset.mem_coe.mpr (hv1 q))
          have p1 := hAa.lt_iff_gt (Finset.mem_coe.mpr ha0) (Finset.mem_coe.mpr (hv1 p))
          have p2 := hAa.lt_iff_gt (Finset.mem_coe.mpr ha0) (Finset.mem_coe.mpr (hv1 q))
          have q1 := hamin _ (hv1 p)
          have q2 := hamin _ (hv1 q)
          have w1 := hw p
          have w2 := hw q
          rcases hv p with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hv q with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
            rw [a2, c2] <;> omega
        exact k1.trans ((hgΦ v0 b0).trans (k3.trans ((hgΦ v hvN).symm.trans k2.symm)))
    · -- g descend sur A et sur B
      obtain ⟨v0, hv0, ht0⟩ := placer w A (by omega)
      obtain ⟨v1, hv1, ht1⟩ := placer u B (by omega)
      obtain ⟨v, hv⟩ := apart n v1
      have b0 : ∀ p, v0 p < n + n + 1 := fun p => by
        have := Finset.mem_range.mp (hA (hv0 p))
        omega
      have b2 : ∀ p, n < v1 p ∧ v1 p < n + n + 1 := fun p => Finset.mem_Ioo.mp (hB (hv1 p))
      have hvN : ∀ p, v p < n + n + 1 := fun p => by
        have := hv p
        have := b2 p
        omega
      have k1 : Φ w ↔ Φ v0 := hΦ w v0 fun p q => (ht0 p q).symm
      have k2 : Φ u ↔ Φ v := hΦ u v fun p q => by
        have := hw p
        have := hw q
        have := hv p
        have := hv q
        have := b2 p
        have := b2 q
        have := ht1 p q
        omega
      have k3 : (Φ fun p => g (v0 p)) ↔ Φ fun p => g (v p) := hΦ _ _ fun p q => by
        have t0 := ht0 q p
        have t1 := ht1 q p
        have s0 := hAa.lt_iff_gt (Finset.mem_coe.mpr (hv0 p)) (Finset.mem_coe.mpr (hv0 q))
        have s1 := hBa.lt_iff_gt (Finset.mem_coe.mpr (hv1 p)) (Finset.mem_coe.mpr (hv1 q))
        have p1 := pos (v1 p) (b2 p).2 (b2 p).1.ne'
        have p2 := pos (v1 q) (b2 q).2 (b2 q).1.ne'
        have w1 := hw p
        have w2 := hw q
        rcases hv p with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hv q with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
          rw [a2, c2] <;> omega
      exact k2.trans ((hgΦ v hvN).trans (k3.symm.trans ((hgΦ v0 b0).symm.trans k1.symm)))

/-- De même quand plusieurs membres, les plus petits, passent ensemble au bout. -/
theorem tourne_bloc {P : Type} [Finite P] {Φ : (P → ℕ) → Prop}
    (hΦ : ∀ u w : P → ℕ, (∀ p q, u p < u q ↔ w p < w q) → (Φ u ↔ Φ w))
    (hg : ∀ N c : ℕ, c < N → ∃ g : ℕ → ℕ, g c = 0 ∧
      (∀ i j, i < N → j < N → g i = g j → i = j) ∧
      ∀ v : P → ℕ, (∀ p, v p < N) → (Φ v ↔ Φ fun p => g (v p)))
    (u : P → ℕ) (M : ℕ) (hM : ∀ p, u p < M) :
    ∀ t, t ≤ M → ∀ w : P → ℕ,
      (∀ p, (u p < t ∧ w p = u p + M) ∨ (t ≤ u p ∧ w p = u p)) → (Φ u ↔ Φ w) := by
  intro t
  induction t with
  | zero =>
    intro _ w hw
    have e : u = w := funext fun p => by
      have := hw p
      omega
    rw [e]
  | succ t ih =>
    intro ht w hw
    obtain ⟨x, hx⟩ : ∃ x : P → ℕ,
        ∀ p, (u p < t ∧ x p = u p + M) ∨ (t ≤ u p ∧ x p = u p) := by
      classical
      refine ⟨fun p => if u p < t then u p + M else u p, fun p => ?_⟩
      by_cases h : u p < t
      · exact Or.inl ⟨h, ite_eq_left h⟩
      · exact Or.inr ⟨not_lt.mp h, ite_eq_right h⟩
    refine (ih (by omega) x hx).trans (tourne_un hΦ hg x w t (M + t) fun p => ?_)
    have := hx p
    have := hw p
    have := hM p
    omega

/-- Trois nombres se suivent en tournant toujours dans le même sens. -/
def EnTournant (x y z : ℕ) : Prop := (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

/-- Φ ne dépend alors que de la disposition des membres sur un anneau. -/
theorem meme_tour {P : Type} [Finite P] {Φ : (P → ℕ) → Prop}
    (hΦ : ∀ u w : P → ℕ, (∀ p q, u p < u q ↔ w p < w q) → (Φ u ↔ Φ w))
    (hg : ∀ N c : ℕ, c < N → ∃ g : ℕ → ℕ, g c = 0 ∧
      (∀ i j, i < N → j < N → g i = g j → i = j) ∧
      ∀ v : P → ℕ, (∀ p, v p < N) → (Φ v ↔ Φ fun p => g (v p)))
    (u w : P → ℕ) (h1 : ∀ p q, u p = u q ↔ w p = w q)
    (h2 : ∀ p q s, EnTournant (u p) (u q) (u s) ↔ EnTournant (w p) (w q) (w s)) : Φ u ↔ Φ w := by
  classical
  by_cases hP : Nonempty P
  · have : Fintype P := Fintype.ofFinite P
    obtain ⟨p0, -, hp0⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    obtain ⟨p1, -, hp1⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    have hmin : ∀ p, w p0 ≤ w p := fun p => hp0 p (Finset.mem_univ p)
    have hmax : ∀ p, u p < u p1 + 1 := fun p => Nat.lt_succ_of_le (hp1 p (Finset.mem_univ p))
    obtain ⟨x, hx⟩ : ∃ x : P → ℕ, ∀ p, (u p < u p0 ∧ x p = u p + (u p1 + 1)) ∨
        (u p0 ≤ u p ∧ x p = u p) := by
      refine ⟨fun p => if u p < u p0 then u p + (u p1 + 1) else u p, fun p => ?_⟩
      by_cases h : u p < u p0
      · exact Or.inl ⟨h, ite_eq_left h⟩
      · exact Or.inr ⟨not_lt.mp h, ite_eq_right h⟩
    refine (tourne_bloc hΦ hg u (u p1 + 1) hmax (u p0) (hmax p0).le x hx).trans
      (hΦ x w fun p q => ?_)
    have e1 := h1 p0 p
    have e2 := h1 p0 q
    have e3 := h1 p q
    have e4 := h2 p0 p q
    have m1 := hmin p
    have m2 := hmin q
    have m3 := hmax p
    have m4 := hmax q
    have x1 := hx p
    have x2 := hx q
    unfold EnTournant at e4
    omega
  · have e : u = w := funext fun p => absurd ⟨p⟩ hP
    rw [e]

/-- La relation k se lit sur l'anneau des nombres : elle ne dépend que des membres répétés et de la
façon dont les autres se suivent en tournant. -/
def LitAnneau (D : Relations a ℕ) (k : K) : Prop :=
  ∀ u w : a k → ℕ, (∀ p q, u p = u q ↔ w p = w q) →
    (∀ p q s, EnTournant (u p) (u q) (u s) ↔ EnTournant (w p) (w q) (w s)) → (D k u ↔ D k w)

/-- Si la loi est parfaite, ce qui se lit sur la ligne se lit déjà sur l'anneau. -/
theorem lit_anneau {L : Loi a} (hL : Parfaite L) {D : Relations a ℕ} (hD : L.admet ℕ D) {k : K}
    (hf : Finite (a k)) (hk : LitLigne D k) : LitAnneau D k := by
  classical
  refine fun u w h1 h2 => meme_tour (Φ := D k) hk ?_ u w h1 h2
  intro N c hc
  obtain ⟨f, hfc⟩ := hL.2 (Fin N) (restreintes D Fin.val)
    (L.parties (Passage.partie D Fin.val_injective) hD) inferInstance ⟨c, hc⟩ ⟨0, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ n (h : n < N), g n = (f.vers ⟨n, h⟩ : ℕ) :=
    ⟨fun n => if h : n < N then (f.vers ⟨n, h⟩ : ℕ) else n, fun n h => dite_eq_left h⟩
  refine ⟨g, ?_, fun i j hi hj e => ?_, fun v hv => ?_⟩
  · rw [hg c hc, hfc]
  · rw [hg i hi, hg j hj] at e
    exact congrArg Fin.val (f.distinct (Fin.ext e))
  · have e : (fun p => g (v p)) = Fin.val ∘ (f.vers ∘ fun p => (⟨v p, hv p⟩ : Fin N)) :=
      funext fun p => hg (v p) (hv p)
    rw [e]
    exact f.garde k fun p => ⟨v p, hv p⟩

/-- Si la loi est parfaite et admet une infinité de marques, alors, à tout stade, on peut disposer
les marques sur un anneau de sorte que toutes les relations se lisent sur cet anneau : elles ne
dépendent que des marques répétées et de la façon dont les autres se suivent en tournant. -/
theorem parfaite_en_anneau {L : Loi a} (hL : Parfaite L) (hf : ∀ k, Finite (a k))
    {E : Type} [Infinite E] {rE : Relations a E} (hE : L.admet E rE) {S : Type}
    {r : Relations a S} (hS : L.admet S r) :
    ∃ ρ : Relations (fun _ : Unit => Place3) S, anneau.admet S ρ ∧ ∀ k (v w : a k → S),
      (∀ p q, v p = v q ↔ w p = w q) →
      (∀ p q s, ρ () (triple (v p) (v q) (v s)) ↔ ρ () (triple (w p) (w q) (w s))) →
        (r k v ↔ r k w) := by
  choose D hD lit using serie_uniforme L hf hE
  obtain ⟨U, J, h1, h2, h3⟩ := rangs_successifs hL.1 hD hS
  refine ⟨fun _ t => ∀ᶠ i in (U : Filter (Finset S × Finset K)),
    EnTournant (J i (t Place3.un)) (J i (t Place3.deux)) (J i (t Place3.trois)),
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y z h
    have k1 : ∀ᶠ i in (U : Filter (Finset S × Finset K)),
        EnTournant (J i x) (J i y) (J i z) := h
    have k2 : ∀ᶠ i in (U : Filter (Finset S × Finset K)),
        EnTournant (J i y) (J i z) (J i x) := k1.mono fun i hi => by
      unfold EnTournant at hi ⊢
      omega
    exact k2
  · intro x y z h h'
    have k1 : ∀ᶠ i in (U : Filter (Finset S × Finset K)),
        EnTournant (J i x) (J i y) (J i z) := h
    have k2 : ∀ᶠ i in (U : Filter (Finset S × Finset K)),
        EnTournant (J i z) (J i y) (J i x) := h'
    obtain ⟨i, hi, hi'⟩ := (k1.and k2).exists
    unfold EnTournant at hi hi'
    omega
  · intro x y z w h h'
    have k1 : ∀ᶠ i in (U : Filter (Finset S × Finset K)),
        EnTournant (J i x) (J i y) (J i z) := h
    have k2 : ∀ᶠ i in (U : Filter (Finset S × Finset K)),
        EnTournant (J i x) (J i z) (J i w) := h'
    have k3 : ∀ᶠ i in (U : Filter (Finset S × Finset K)),
        EnTournant (J i x) (J i y) (J i w) := (k1.and k2).mono fun i hi => by
      obtain ⟨hi1, hi2⟩ := hi
      unfold EnTournant at hi1 hi2 ⊢
      omega
    exact k3
  · intro x y z d1 d2 d3
    have h : ∀ᶠ i in (U : Filter (Finset S × Finset K)),
        EnTournant (J i x) (J i y) (J i z) ∨ EnTournant (J i z) (J i y) (J i x) :=
      ((h1 x y d1).and ((h1 y z d2).and (h1 z x d3))).mono fun i hi => by
        obtain ⟨n1, n2, n3⟩ := hi
        unfold EnTournant
        omega
    rcases Ultrafilter.eventually_or.mp h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro k v w hvw hvw'
    have := hf k
    have pareil : ∀ t : a k → S, ∀ᶠ i in (U : Filter (Finset S × Finset K)), ∀ p q,
        (J i (t p) = J i (t q) ↔ t p = t q) := fun t =>
      Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q => by
        by_cases e : t p = t q
        · exact Filter.Eventually.of_forall fun i => ⟨fun _ => e, fun _ => congrArg (J i) e⟩
        · exact (h1 _ _ e).mono fun i hi => ⟨fun e' => absurd e' hi, fun e' => absurd e' e⟩
    have lire : ∀ t : a k → S, ∀ᶠ i in (U : Filter (Finset S × Finset K)), ∀ p q s,
        (EnTournant (J i (t p)) (J i (t q)) (J i (t s)) ↔
          ∀ᶠ j in (U : Filter (Finset S × Finset K)),
            EnTournant (J j (t p)) (J j (t q)) (J j (t s))) := fun t =>
      Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q =>
        Filter.eventually_all.mpr fun s =>
          tranche U fun i => EnTournant (J i (t p)) (J i (t q)) (J i (t s))
    obtain ⟨i, c1, c2, b1, b2, b3, b4, b5⟩ := ((pareil v).and ((pareil w).and ((lire v).and
      ((lire w).and ((h2 k).and ((h3 k (hf k) v).and (h3 k (hf k) w))))))).exists
    exact b4.trans ((lit_anneau hL (hD i.2) (hf k) (lit i.2 k b3) _ _
      (fun p q => (c1 p q).trans ((hvw p q).trans (c2 p q).symm))
      (fun p q s => (b1 p q s).trans ((hvw' p q s).trans (b2 p q s).symm))).trans b5.symm)

/-- Les trois traits réunis. Si aucune multitude n'épuise la loi, si elle dit la même chose de deux
groupes d'autant de marques, et si aucune marque n'est d'exception dans son groupe, alors toutes ses
relations se lisent sur un anneau. -/
theorem continu_en_anneau {L : Loi a} (hf : ∀ k, Finite (a k)) (h1 : Inepuisable L)
    (h2 : Parfaite L) {S : Type} {r : Relations a S} (hS : L.admet S r) :
    ∃ ρ : Relations (fun _ : Unit => Place3) S, anneau.admet S ρ ∧ ∀ k (v w : a k → S),
      (∀ p q, v p = v q ↔ w p = w q) →
      (∀ p q s, ρ () (triple (v p) (v q) (v s)) ↔ ρ () (triple (w p) (w q) (w s))) →
        (r k v ↔ r k w) := by
  obtain ⟨rE, hE⟩ := h1 ℕ
  exact parfaite_en_anneau h2 hf hE hS

end LoiGenerale
