module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Dízimas periódicas são exatamente os números racionais

`casas x i` é a `i`-ésima casa decimal de `x` depois da vírgula, contando a partir de `0`.
Uma dízima periódica é um número cujas casas, a partir de alguma posição `N`, se repetem
com algum período `p > 0`. Não há limite nenhum para o tamanho de `N` ou de `p`.
-/

@[expose] public section

namespace Piracional

open Real Finset

/-- A partir da posição `N`, a sequência `a` se repete a cada `p` posições. -/
def RepeteDesde {α : Type*} (a : ℕ → α) (N p : ℕ) : Prop :=
  0 < p ∧ ∀ n, N ≤ n → a (n + p) = a n

/-- As casas decimais de `x` depois da vírgula. -/
noncomputable def casas (x : ℝ) : ℕ → Fin 10 := Real.digits (Int.fract x) 10

/-- `x` é dízima periódica: existem um começo `N` e um período `p`, de qualquer tamanho. -/
def EhDizimaPeriodica (x : ℝ) : Prop := ∃ N p, RepeteDesde (casas x) N p

/-- Um número é a sua parte inteira mais o que as casas decimais representam. -/
theorem parte_inteira_add_casas (x : ℝ) : (⌊x⌋ : ℝ) + ofDigits (casas x) = x := by
  rw [casas, ofDigits_digits (by norm_num) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
  exact Int.floor_add_fract x

/-- Uma soma finita de casas decimais é racional. -/
theorem soma_finita_racional (a : ℕ → Fin 10) (n : ℕ) :
    ∃ q : ℚ, (q : ℝ) = ∑ i ∈ range n, ofDigitsTerm a i :=
  ⟨∑ i ∈ range n, ((a i : ℕ) : ℚ) * ((10 : ℚ) ^ (i + 1))⁻¹, by
    push_cast [ofDigitsTerm]; rfl⟩

/-- Se as casas se repetem desde `N` com período `p`, o número é uma fração.
É o truque escolar da fração geratriz, válido para `N` e `p` arbitrários. -/
theorem racional_de_repete {a : ℕ → Fin 10} {N p : ℕ} (h : RepeteDesde a N p) :
    ∃ q : ℚ, (q : ℝ) = ofDigits a := by
  obtain ⟨hp, hrep⟩ := h
  set c : ℕ → Fin 10 := fun i ↦ a (i + N) with hc
  have hshift : (fun i ↦ c (i + p)) = c := by
    funext i
    have := hrep (i + N) (Nat.le_add_left _ _)
    simpa [hc, Nat.add_right_comm] using this
  obtain ⟨s, hs⟩ := soma_finita_racional c p
  obtain ⟨t, ht⟩ := soma_finita_racional a N
  have h1 := ofDigits_eq_sum_add_ofDigits c p
  have h2 := ofDigits_eq_sum_add_ofDigits a N
  rw [hshift, ← hs] at h1
  rw [← ht] at h2
  have hpow : (1 : ℝ) < 10 ^ p := one_lt_pow₀ (by norm_num) hp.ne'
  have hne : (10 : ℝ) ^ p - 1 ≠ 0 := by linarith
  have hT : ofDigits c = s * 10 ^ p / (10 ^ p - 1) := by
    rw [eq_div_iff hne]
    have h10 : (10 : ℝ) ^ p ≠ 0 := by positivity
    push_cast at h1
    field_simp at h1
    linarith
  refine ⟨t + ((10 : ℚ) ^ N)⁻¹ * (s * 10 ^ p / (10 ^ p - 1)), ?_⟩
  rw [h2]
  change _ = (t : ℝ) + _ * ofDigits c
  rw [hT]
  push_cast
  rfl

/-- **Ida.** Toda dízima periódica é racional. -/
theorem racional_de_dizima {x : ℝ} (h : EhDizimaPeriodica x) : ∃ q : ℚ, (q : ℝ) = x := by
  obtain ⟨N, p, h⟩ := h
  obtain ⟨q, hq⟩ := racional_de_repete h
  have hx := parte_inteira_add_casas x
  rw [← hq] at hx
  exact ⟨(⌊x⌋ : ℚ) + q, by push_cast; exact hx⟩

/-- Se `x * 10 ^ (m + 1)` e `x * 10 ^ (n + 1)` diferem por um múltiplo inteiro de 10
(usando só a parte fracionária de `x`), as casas `m` e `n` de `x` são iguais. -/
theorem casa_eq_de_sub_multiplo {x : ℝ} {m n : ℕ} {K : ℤ}
    (h : Int.fract x * 10 ^ (m + 1) = Int.fract x * 10 ^ (n + 1) + 10 * K) :
    casas x m = casas x n := by
  have hx := Int.fract_nonneg x
  have h1 : (⌊Int.fract x * 10 ^ (m + 1)⌋₊ : ℤ) = ⌊Int.fract x * 10 ^ (m + 1)⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  have h2 : (⌊Int.fract x * 10 ^ (n + 1)⌋₊ : ℤ) = ⌊Int.fract x * 10 ^ (n + 1)⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  have h3 : ⌊Int.fract x * 10 ^ (m + 1)⌋ = ⌊Int.fract x * 10 ^ (n + 1)⌋ + 10 * K := by
    rw [h, ← Int.floor_add_intCast]; push_cast; rfl
  apply Fin.ext
  simp only [casas, Real.digits, Fin.val_ofNat, Nat.cast_ofNat]
  omega

/-- As casas `1, 2, 3, 1, 2, 3, ...` do exemplo `0,123123123...`. -/
def umDoisTres (i : ℕ) : Fin 10 := if i % 3 = 0 then 1 else if i % 3 = 1 then 2 else 3

/-- O exemplo `0,123123123...`: repete desde o começo com período 3 e vale `41/333`. -/
theorem exemplo_123 : RepeteDesde umDoisTres 0 3 ∧ ofDigits umDoisTres = 41 / 333 := by
  have hrep : ∀ n, umDoisTres (n + 3) = umDoisTres n := fun n ↦ by simp [umDoisTres]
  refine ⟨⟨by norm_num, fun n _ ↦ hrep n⟩, ?_⟩
  have h := ofDigits_eq_sum_add_ofDigits umDoisTres 3
  rw [funext hrep] at h
  norm_num [Finset.sum_range_succ, ofDigitsTerm, umDoisTres] at h
  linarith

/-- **Volta.** Todo racional é dízima periódica: na divisão longa só há finitos restos,
então algum resto se repete e, dali em diante, tudo se repete. -/
theorem dizima_de_racional (q : ℚ) : EhDizimaPeriodica (q : ℝ) := by
  -- restos da divisão longa: `10 ^ i * num` módulo `den`
  let r : ℕ → ZMod q.den := fun i ↦ (10 : ZMod q.den) ^ i * (q.num : ZMod q.den)
  have : NeZero q.den := ⟨q.den_nz⟩
  obtain ⟨i, j, hij, hr⟩ : ∃ i j, i < j ∧ r i = r j := by
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite r
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨i, j, h', h⟩
    · exact ⟨j, i, h', h.symm⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (10 : ℤ) ^ j * q.num - 10 ^ i * q.num = q.den * k := by
    have : (((10 : ℤ) ^ i * q.num : ℤ) : ZMod q.den) = ((10 : ℤ) ^ j * q.num : ℤ) := by
      push_cast; exact hr
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have hkR : (q : ℝ) * 10 ^ j = q * 10 ^ i + k := by
    have hk' : (10 : ℝ) ^ j * q.num - 10 ^ i * q.num = q.den * k := by exact_mod_cast hk
    rw [← hq] at hk'
    apply mul_right_cancel₀ hden
    linear_combination hk'
  refine ⟨i, j - i, by omega, fun n hn ↦ ?_⟩
  -- multiplicar por `10 ^ (j - i)` só soma um múltiplo de 10 ao número antes da vírgula
  refine casa_eq_de_sub_multiplo (K := (k - ⌊(q : ℝ)⌋ * (10 ^ j - 10 ^ i)) * 10 ^ (n - i)) ?_
  have e1 : n + (j - i) + 1 = j + (n - i) + 1 := by omega
  have e2 : (10 : ℝ) ^ (n + 1) = 10 ^ i * 10 ^ (n - i) * 10 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [e1, e2, pow_succ, pow_add, Int.fract]
  push_cast
  linear_combination (10 ^ (n - i) * 10) * hkR

/-- **Dízima periódica ⟺ racional.** -/
theorem dizima_iff_racional (x : ℝ) : EhDizimaPeriodica x ↔ ∃ q : ℚ, (q : ℝ) = x :=
  ⟨racional_de_dizima, by rintro ⟨q, rfl⟩; exact dizima_de_racional q⟩

/-- Irracional significa exatamente "não é dízima periódica". -/
theorem irracional_iff_nao_dizima (x : ℝ) : Irrational x ↔ ¬ EhDizimaPeriodica x := by
  rw [dizima_iff_racional]; rfl

end Piracional
