import Target

private def AntiTribonacci.used (A B C D : ℕ → ℕ) (n x : ℕ) : Prop :=
  ∃ i : ℕ, 0 < i ∧ i < n ∧ (x = A i ∨ x = B i ∨ x = C i ∨ x = D i)

private def AntiTribonacci.rule (A B C D : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n →
    IsLeast {x : ℕ | 0 < x ∧ ¬ AntiTribonacci.used A B C D n x} (A n) ∧
    IsLeast {x : ℕ | 0 < x ∧ ¬ AntiTribonacci.used A B C D n x ∧ x ≠ A n} (B n) ∧
    IsLeast {x : ℕ | 0 < x ∧ ¬ AntiTribonacci.used A B C D n x ∧ x ≠ A n ∧ x ≠ B n} (C n) ∧
    D n = A n + B n + C n

private def AntiTribonacci.bounds (A B C D : ℕ → ℕ) (n : ℕ) : Prop :=
  (0 ≤ 10 * (n : ℤ) - 6 - 3 * (A n : ℤ) ∧ 10 * (n : ℤ) - 6 - 3 * (A n : ℤ) ≤ 2) ∧
  (0 ≤ 10 * (n : ℤ) - 2 - 3 * (B n : ℤ) ∧ 10 * (n : ℤ) - 2 - 3 * (B n : ℤ) ≤ 3) ∧
  (0 ≤ 10 * (n : ℤ) + 1 - 3 * (C n : ℤ) ∧ 10 * (n : ℤ) + 1 - 3 * (C n : ℤ) ≤ 3) ∧
  (0 ≤ 10 * (n : ℤ) - 3 - (D n : ℤ) ∧ 10 * (n : ℤ) - 3 - (D n : ℤ) ≤ 2)

private theorem AntiTribonacci.used_next {A B C D : ℕ → ℕ} {n x : ℕ} (hn : 0 < n) :
    AntiTribonacci.used A B C D (n + 1) x ↔ AntiTribonacci.used A B C D n x ∨
      x = A n ∨ x = B n ∨ x = C n ∨ x = D n := by
  constructor
  · rintro ⟨i, hi, hin, hx⟩
    by_cases he : i = n
    · right
      simpa [he] using hx
    · exact Or.inl ⟨i, hi, by omega, hx⟩
  · rintro (⟨i, hi, hin, hx⟩ | hx)
    · exact ⟨i, hi, by omega, hx⟩
    · exact ⟨n, hn, by omega, hx⟩

private theorem AntiTribonacci.read_row {A B C D : ℕ → ℕ}
    (h : AntiTribonacci.rule A B C D) {n a b c : ℕ} (hn : 0 < n)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hpattern : ∀ x, 0 < x → x ≤ c →
      (¬ AntiTribonacci.used A B C D n x ↔ x = a ∨ x = b ∨ x = c)) :
    A n = a ∧ B n = b ∧ C n = c ∧ D n = a + b + c := by
  obtain ⟨hA, hB, hC, hD⟩ := h n hn
  have hea : A n = a := by
    have hle := hA.2 ⟨ha, (hpattern a ha (by omega)).2 (Or.inl rfl)⟩
    have hor := (hpattern _ hA.1.1 (by omega)).1 hA.1.2
    omega
  have heb : B n = b := by
    have hle := hB.2 ⟨by omega, (hpattern b (by omega) (by omega)).2 (Or.inr (Or.inl rfl)),
      by omega⟩
    have hor := (hpattern _ hB.1.1 (by omega)).1 hB.1.2.1
    have hne := hB.1.2.2
    omega
  have hec : C n = c := by
    have hle := hC.2 ⟨by omega, (hpattern c (by omega) le_rfl).2 (Or.inr (Or.inr rfl)),
      by omega, by omega⟩
    have hor := (hpattern _ hC.1.1 hle).1 hC.1.2.1
    have hnA := hC.1.2.2.1
    have hnB := hC.1.2.2.2
    omega
  exact ⟨hea, heb, hec, by rw [hD, hea, heb, hec]⟩

private theorem AntiTribonacci.finish_block {A B C D : ℕ → ℕ}
    (h : AntiTribonacci.rule A B C D) (k gap : ℕ) (hg₁ : 5 ≤ gap) (hg₂ : gap ≤ 7)
    (hstart : ∀ x, 0 < x → x ≤ 10 * k + 10 →
      (AntiTribonacci.used A B C D (3 * k + 2) x ↔ x ≤ 10 * k + 3 ∨ x = 10 * k + gap)) :
    AntiTribonacci.bounds A B C D (3 * k + 2) ∧
    AntiTribonacci.bounds A B C D (3 * k + 3) ∧
    (∀ x, 0 < x → x ≤ 10 * (k + 1) → AntiTribonacci.used A B C D (3 * (k + 1) + 1) x) := by
  let b := 10 * k + (if gap = 5 then 6 else 5)
  let c := 10 * k + (if gap = 7 then 6 else 7)
  have hcases : gap = 5 ∨ gap = 6 ∨ gap = 7 := by omega
  have hpattern : ∀ x, 0 < x → x ≤ c →
      (¬ AntiTribonacci.used A B C D (3 * k + 2) x ↔ x = 10 * k + 4 ∨ x = b ∨ x = c) := by
    intro x hx hxc
    have hcu : c ≤ 10 * k + 10 := by unfold c; split <;> omega
    rw [hstart x hx (hxc.trans hcu)]
    rcases hcases with rfl | rfl | rfl <;> simp [b, c] at * <;> omega
  have hb : 10 * k + 4 < b := by unfold b; split <;> omega
  have hc : b < c := by
    rcases hcases with rfl | rfl | rfl <;> simp [b, c]
  obtain ⟨ha₂, hb₂, hc₂, hd₂⟩ :=
    AntiTribonacci.read_row h (by omega) (by omega) hb hc hpattern
  have hend : ∀ x, 0 < x → x ≤ 10 * k + 10 →
      (AntiTribonacci.used A B C D (3 * k + 3) x ↔ x ≤ 10 * k + 7) := by
    intro x hx hxu
    rw [show 3 * k + 3 = (3 * k + 2) + 1 by omega, AntiTribonacci.used_next (by omega),
      hstart x hx hxu, ha₂, hb₂, hc₂, hd₂]
    rcases hcases with rfl | rfl | rfl <;> simp [b, c] <;> omega
  have hpattern₃ : ∀ x, 0 < x → x ≤ 10 * k + 10 →
      (¬ AntiTribonacci.used A B C D (3 * k + 3) x ↔
        x = 10 * k + 8 ∨ x = 10 * k + 9 ∨ x = 10 * k + 10) := by
    intro x hx hxu
    rw [hend x hx hxu]
    omega
  obtain ⟨ha₃, hb₃, hc₃, hd₃⟩ :=
    AntiTribonacci.read_row h (by omega) (by omega) (by omega) (by omega) hpattern₃
  refine ⟨?_, ?_, ?_⟩
  · unfold AntiTribonacci.bounds
    rw [ha₂, hb₂, hc₂, hd₂]
    rcases hcases with rfl | rfl | rfl <;> simp [b, c] <;> omega
  · unfold AntiTribonacci.bounds
    rw [ha₃, hb₃, hc₃, hd₃]
    omega
  · intro x hx hxu
    rw [show 3 * (k + 1) + 1 = (3 * k + 3) + 1 by omega,
      AntiTribonacci.used_next (by omega), hend x hx (by omega), ha₃, hb₃, hc₃, hd₃]
    omega

private theorem AntiTribonacci.block_induction {A B C D : ℕ → ℕ}
    (h : AntiTribonacci.rule A B C D) (k : ℕ) :
    (∀ n, 0 < n → n ≤ 3 * k → AntiTribonacci.bounds A B C D n) ∧
    (∀ x, 0 < x → x ≤ 10 * k → AntiTribonacci.used A B C D (3 * k + 1) x) := by
  induction k with
  | zero =>
    exact ⟨fun _ hx hxu => by omega, fun _ hx hxu => by omega⟩
  | succ k ih =>
    obtain ⟨hprevious, hcovered⟩ := ih
    have hband (i x : ℕ) (hi : 0 < i) (hip : i ≤ 3 * k)
        (hlo : 10 * k < x) (hhi : x ≤ 10 * k + 10)
        (hx : x = A i ∨ x = B i ∨ x = C i ∨ x = D i) :
        i = k + 1 ∧ x = D i := by
      have hiBounds := hprevious i hi hip
      unfold AntiTribonacci.bounds at hiBounds
      omega
    have hbefore (x : ℕ) (hlo : 10 * k < x) (hhi : x ≤ 10 * k + 10) :
        AntiTribonacci.used A B C D (3 * k + 1) x ↔
          0 < k ∧ x = D (k + 1) := by
      constructor
      · rintro ⟨i, hi, hip, hx⟩
        obtain ⟨hix, hd⟩ := hband i x hi (by omega) hlo hhi hx
        subst i
        exact ⟨by omega, hd⟩
      · rintro ⟨hk, rfl⟩
        exact ⟨k + 1, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩
    have hreserve (hk : 0 < k) : 10 * k + 5 ≤ D (k + 1) ∧ D (k + 1) ≤ 10 * k + 7 := by
      have hb := (hprevious (k + 1) (by omega) (by omega)).2.2.2
      omega
    have hpattern : ∀ x, 0 < x → x ≤ 10 * k + 3 →
        (¬ AntiTribonacci.used A B C D (3 * k + 1) x ↔
          x = 10 * k + 1 ∨ x = 10 * k + 2 ∨ x = 10 * k + 3) := by
      intro x hx hxu
      by_cases hlo : x ≤ 10 * k
      · have hu := hcovered x hx hlo
        simp [hu]
        omega
      · rw [hbefore x (by omega) (by omega)]
        have hno : ¬ (0 < k ∧ x = D (k + 1)) := by
          rintro ⟨hk, he⟩
          have hD := hreserve hk
          omega
        simp [hno]
        omega
    obtain ⟨ha₁, hb₁, hc₁, hd₁⟩ :=
      AntiTribonacci.read_row h (by omega) (by omega) (by omega) (by omega) hpattern
    have hbound₁ : AntiTribonacci.bounds A B C D (3 * k + 1) := by
      unfold AntiTribonacci.bounds
      rw [ha₁, hb₁, hc₁, hd₁]
      omega
    let gap := D (k + 1) - 10 * k
    have hgap : 5 ≤ gap ∧ gap ≤ 7 ∧ D (k + 1) = 10 * k + gap := by
      by_cases hk : 0 < k
      · have hd := hreserve hk
        dsimp [gap]
        omega
      · have hk0 : k = 0 := by omega
        subst k
        norm_num [gap] at *
        omega
    have hstart (x : ℕ) (hx : 0 < x) (hxu : x ≤ 10 * k + 10) :
        AntiTribonacci.used A B C D (3 * k + 2) x ↔ x ≤ 10 * k + 3 ∨ x = 10 * k + gap := by
      rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega,
        AntiTribonacci.used_next (by omega), ha₁, hb₁, hc₁]
      by_cases hlo : x ≤ 10 * k
      · have hu := hcovered x hx hlo
        simp [hu]
        omega
      · rw [hbefore x (by omega) hxu, hgap.2.2]
        by_cases hk : 0 < k
        · rw [hd₁]
          omega
        · have hk0 : k = 0 := by omega
          subst k
          have hds := hgap.2.2
          norm_num at hds ⊢
          omega
    obtain ⟨hbound₂, hbound₃, hcoverNext⟩ :=
      AntiTribonacci.finish_block h k gap hgap.1 hgap.2.1 hstart
    refine ⟨?_, hcoverNext⟩
    intro n hn hnk
    by_cases hnk' : n ≤ 3 * k
    · exact hprevious n hn hnk'
    · have hnNew : n = 3 * k + 1 ∨ n = 3 * k + 2 ∨ n = 3 * k + 3 := by omega
      rcases hnNew with rfl | rfl | rfl
      · exact hbound₁
      · exact hbound₂
      · exact hbound₃

theorem wishpool_solution : wishpool_target_prop := by
  intro A B C D h n hn
  exact (AntiTribonacci.block_induction h n).1 n hn (by omega)
