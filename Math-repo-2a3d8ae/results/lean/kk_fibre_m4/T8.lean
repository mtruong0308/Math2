import T7

open PhiOrbit

namespace FibreLocal

theorem local_other (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ∀ i : ℕ, (Fibre.squareDivSum (p ^ i) : ℤ) = GoldenStep5.fibreCount (p ^ i) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h5dvd : ¬ (5 ∣ p) := by
    intro hd
    exact hp5 (((Nat.dvd_prime hp).mp hd).resolve_left (by norm_num)).symm
  have hchi : GoldenStep5.chi5 p = 1 ∨ GoldenStep5.chi5 p = -1 := by
    rcases GoldenStep5.chi5_eq_or p with h | h | h
    · exact absurd ((GoldenStep5.chi5_eq_zero_iff p).mp h) h5dvd
    · exact Or.inl h
    · exact Or.inr h
  rcases hchi with h1 | hm1
  · have hsq : ∀ i : ℕ, (Fibre.squareDivSum (p ^ i) : ℤ) = (i : ℤ) + 1 := by
      apply ind_two
      · rw [sqDS_zero p hp]; norm_num
      · rw [sqDS_one p hp, rho_prime p hp2 hp5, h1]; norm_num
      · intro j hj
        rw [sqDS_step p hp j, rho_prime_pow (p := p) hp2 hp5 (j+1), h1]
        norm_num
        push_cast
        rw [hj]; ring
    have hfc : ∀ i : ℕ, GoldenStep5.fibreCount (p ^ i) = (i : ℤ) + 1 := by
      apply ind_two
      · rw [fc_zero p hp]; norm_num
      · rw [fc_one p hp, h1]; norm_num
      · intro j hj
        rw [fibreCount_step p hp j, h1]
        push_cast
        rw [hj]; ring
    intro i
    rw [hsq i, hfc i]
  · have hsq : ∀ i : ℕ, (Fibre.squareDivSum (p ^ i) : ℤ) = (if Even i then 1 else 0) := by
      apply ind_two
      · rw [sqDS_zero p hp]; norm_num
      · rw [sqDS_one p hp, rho_prime p hp2 hp5, hm1]; norm_num
      · intro j hj
        rw [sqDS_step p hp j, rho_prime_pow (p := p) hp2 hp5 (j+1), hm1]
        norm_num
        simp only [even_add_two]
        exact hj
    have hfc : ∀ i : ℕ, GoldenStep5.fibreCount (p ^ i) = (if Even i then 1 else 0) := by
      apply ind_two
      · rw [fc_zero p hp]; norm_num
      · rw [fc_one p hp, hm1]; norm_num
      · intro j hj
        rw [fibreCount_step p hp j, hm1]
        have h2 : (-1 : ℤ) ^ (j + 2) = -((-1) ^ (j + 1)) := by rw [pow_succ]; ring
        simp only [even_add_two]
        rw [hj, h2]; ring
    intro i
    rw [hsq i, hfc i]

theorem local_prime_pow (p : ℕ) (hp : p.Prime) (i : ℕ) (hi : 1 ≤ i) :
    (Fibre.squareDivSum (p ^ i) : ℤ) = GoldenStep5.fibreCount (p ^ i) := by
  rcases eq_or_ne p 2 with h2 | hp2
  · rw [h2, local_two_sqDS i, local_two_fc i]
  rcases eq_or_ne p 5 with h5 | hp5
  · rw [h5, local_five_sqDS i, local_five_fc i]
  · exact local_other p hp hp2 hp5 i

noncomputable def rhoZ : ArithmeticFunction ℤ :=
  ⟨fun n => (Fibre.rho n : ℤ), by simp [rho_zero]⟩

noncomputable def sqZ : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else if IsSquare n then 1 else 0, by simp⟩

noncomputable def chi5Z : ArithmeticFunction ℤ :=
  ⟨GoldenStep5.chi5, by unfold GoldenStep5.chi5; norm_num⟩

lemma rhoZ_mult : rhoZ.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [rhoZ, Fibre.rho_one]
  · intro m n hcop
    change (Fibre.rho (m * n) : ℤ) = (Fibre.rho m : ℤ) * (Fibre.rho n : ℤ)
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      have hn : n = 1 := (Nat.coprime_zero_left n).mp hcop
      subst hn
      simp [Fibre.rho_one]
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm1
      simp [Fibre.rho_one]
    · rw [Fibre.rho_mul hm hn hcop]
      push_cast
      ring

lemma sqZ_mult : sqZ.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · change (if (1:ℕ) = 0 then (0:ℤ) else if IsSquare 1 then 1 else 0) = 1
    norm_num
  · intro m n hcop
    change (if m * n = 0 then (0:ℤ) else if IsSquare (m * n) then 1 else 0)
      = (if m = 0 then 0 else if IsSquare m then 1 else 0)
        * (if n = 0 then 0 else if IsSquare n then 1 else 0)
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      have hn : n = 1 := (Nat.coprime_zero_left n).mp hcop
      subst hn
      norm_num
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst hm1
      norm_num
    · have hmn : m * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hm' : m ≠ 0 := by omega
      have hn' : n ≠ 0 := by omega
      simp only [hmn, hm', hn', if_false]
      by_cases h1 : IsSquare m <;> by_cases h2 : IsSquare n
      · simp [h1, h2, (isSquare_mul_coprime_iff hcop).mpr ⟨h1, h2⟩]
      · simp [h1, h2, mt (isSquare_mul_coprime_iff hcop).mp]
      · simp [h1, h2, mt (isSquare_mul_coprime_iff hcop).mp]
      · simp [h1, h2, mt (isSquare_mul_coprime_iff hcop).mp]

lemma chi5Z_mult : chi5Z.IsMultiplicative := by
  refine ⟨by change GoldenStep5.chi5 1 = 1; exact GoldenStep5.chi5_one, ?_⟩
  intro m n hcop
  change GoldenStep5.chi5 (m * n) = GoldenStep5.chi5 m * GoldenStep5.chi5 n
  rw [GoldenStep5.chi5_mul]

theorem squareDivSum_eq_conv (N : ℕ) :
    (Fibre.squareDivSum N : ℤ) = (rhoZ * sqZ) N := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => rhoZ i * sqZ j)]
  rw [Fibre.squareDivSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨hdvd, hN0⟩ := Nat.mem_divisors.mp hu
  obtain ⟨k, hk⟩ := hdvd
  have hu0 : 0 < u := Nat.pos_of_mem_divisors hu
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact hN0 hk
  have hdiv : N / u = k := by rw [hk, Nat.mul_div_cancel_left _ hu0]
  have hsqk : sqZ k = (if k = 0 then 0 else if IsSquare k then 1 else 0) := rfl
  have hrhou : rhoZ u = (Fibre.rho u : ℤ) := rfl
  rw [hdiv, hsqk, if_neg hk0, hrhou]
  push_cast
  by_cases h : IsSquare k
  · simp only [if_pos h, mul_one]
  · simp only [if_neg h, mul_zero]

theorem fibreCount_eq_conv (N : ℕ) :
    GoldenStep5.fibreCount N = (ArithmeticFunction.zeta * chi5Z) N := by
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  rfl

/-- **The divisor-sum comparison**: `squareDivSum N = fibreCount N` for `N ≥ 1`. -/
theorem squareDivSum_eq_fibreCount (N : ℕ) (hN : 1 ≤ N) :
    (Fibre.squareDivSum N : ℤ) = GoldenStep5.fibreCount N := by
  have hmult1 : (rhoZ * sqZ).IsMultiplicative := rhoZ_mult.mul sqZ_mult
  have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℤ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have hmult2 : (ArithmeticFunction.zeta * chi5Z).IsMultiplicative := hzeta.mul chi5Z_mult
  have heq : rhoZ * sqZ = ArithmeticFunction.zeta * chi5Z := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult1 _ hmult2]
    intro p i hp
    rcases Nat.eq_zero_or_pos i with hi0 | hi
    · subst hi0
      rw [pow_zero, hmult1.map_one, hmult2.map_one]
    · calc (rhoZ * sqZ) (p ^ i) = (Fibre.squareDivSum (p ^ i) : ℤ) := (squareDivSum_eq_conv _).symm
        _ = GoldenStep5.fibreCount (p ^ i) := local_prime_pow p hp i hi
        _ = (ArithmeticFunction.zeta * chi5Z) (p ^ i) := fibreCount_eq_conv _
  rw [fibreCount_eq_conv, ← heq, squareDivSum_eq_conv]

/-- The integer form of the fibre identity (12.6) for `N ≥ 1`. -/
theorem card_fibre_eq (N : ℕ) (hN : 1 ≤ N) :
    Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)} = Fibre.squareDivSum N := by
  rw [Nat.card_congr (Fibre.fibreEquivTriple N), Nat.card_congr (Fibre.tripleEquivData N)]
  exact Fibre.card_tripleData_eq N hN

theorem card_fibre_eq_fibreCount (N : ℕ) (hN : 1 ≤ N) :
    (Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (N : ℤ)} : ℤ)
      = GoldenStep5.fibreCount N := by
  rw [card_fibre_eq N hN]
  exact squareDivSum_eq_fibreCount N hN

/-- The fibre at `N = 0` is empty. -/
theorem card_fibre_zero :
    Nat.card {d : ℤ × ℤ // PhiOrbit.Fund d ∧ PhiOrbit.Nform d = (0 : ℤ)} = 0 := by
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨d, hd, hN⟩ => ?_⟩
  have hpos := PhiOrbit.Fund.Nform_pos hd
  rw [hN] at hpos
  omega

theorem fibreCount_zero : GoldenStep5.fibreCount 0 = 0 := by
  simp [GoldenStep5.fibreCount]

end FibreLocal
