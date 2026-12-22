module

public import Piracional.Dizima
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# π não é dízima periódica, e o que as casas decimais conseguem (ou não) mostrar

* `pi_nao_e_dizima`: a hipótese "π é uma dízima com período imenso" é falsa.
* `pi_nunca_repete`: a mesma coisa para cada começo `N` e cada período `p`, por maiores que sejam.
* `casas_nao_decidem`: a parte certa da intuição. Olhar um número finito de casas nunca basta
  para saber se um número é dízima. Por isso a prova não pode vir de olhar casas, e não vem.
-/

@[expose] public section

namespace Piracional

open Real

/-- **π não é dízima periódica**, com período de tamanho nenhum. -/
theorem pi_nao_e_dizima : ¬ EhDizimaPeriodica π :=
  (irracional_iff_nao_dizima π).1 irrational_pi

/-- Para qualquer começo `N` e qualquer período `p > 0`, por mais gigantescos que sejam,
existe uma casa depois de `N` em que a repetição falha. -/
theorem pi_nunca_repete (N p : ℕ) (hp : 0 < p) :
    ∃ n, N ≤ n ∧ casas π (n + p) ≠ casas π n := by
  by_contra h
  push Not at h
  exact pi_nao_e_dizima ⟨N, p, hp, h⟩

/-- `x` cortado na casa `n`, com `t` colado depois do corte. -/
noncomputable def cortaECola (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ⌊x⌋ + (⌊Int.fract x * 10 ^ n⌋₊ + t) / 10 ^ n

/-- O número cortado e colado tem a mesma parte inteira e as mesmas `n` primeiras casas de `x`. -/
theorem cortaECola_concorda (x : ℝ) (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ⌊cortaECola x n t⌋ = ⌊x⌋ ∧ ∀ i < n, casas (cortaECola x n t) i = casas x i := by
  set M := ⌊Int.fract x * 10 ^ n⌋₊ with hM
  have hx0 := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  have hMlt : M < 10 ^ n := by
    rw [hM, Nat.floor_lt (by positivity)]
    push_cast
    exact mul_lt_of_lt_one_left (by positivity) hx1
  have hMle : (M : ℝ) + 1 ≤ 10 ^ n := by exact_mod_cast hMlt
  have hg0 : 0 ≤ ((M : ℝ) + t) / 10 ^ n := by positivity
  have hg1 : ((M : ℝ) + t) / 10 ^ n < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hfl : ⌊((M : ℝ) + t) / 10 ^ n⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hg0, hg1⟩
  have hfr : Int.fract (cortaECola x n t) = ((M : ℝ) + t) / 10 ^ n := by
    rw [cortaECola, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨hg0, hg1⟩]
  refine ⟨by rw [cortaECola, Int.floor_intCast_add, hfl, add_zero], fun i hi ↦ ?_⟩
  have hpow : (10 : ℝ) ^ n = 10 ^ (i + 1) * ((10 ^ (n - i - 1) : ℕ) : ℝ) := by
    push_cast; rw [← pow_add]; congr 1; omega
  have hMt : ⌊(M : ℝ) + t⌋₊ = M := by
    rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
  have key : ⌊((M : ℝ) + t) / 10 ^ n * 10 ^ (i + 1)⌋₊ = ⌊Int.fract x * 10 ^ (i + 1)⌋₊ := by
    have a1 : ((M : ℝ) + t) / 10 ^ n * 10 ^ (i + 1) =
        ((M : ℝ) + t) / ((10 ^ (n - i - 1) : ℕ) : ℝ) := by
      rw [hpow]; field_simp
    have a2 : Int.fract x * 10 ^ (i + 1) =
        (Int.fract x * 10 ^ n) / ((10 ^ (n - i - 1) : ℕ) : ℝ) := by
      rw [hpow]; field_simp
    rw [a1, a2, Nat.floor_div_natCast, Nat.floor_div_natCast, hMt]
  simp only [casas, Real.digits, hfr, Nat.cast_ofNat, key]

/-- **Casas decimais, sozinhas, não decidem.** Dado qualquer `x` e qualquer quantidade `n` de
casas conferidas, existe uma dízima periódica e também um número que não é dízima, ambos com
a mesma parte inteira e as mesmas `n` primeiras casas de `x`. -/
theorem casas_nao_decidem (x : ℝ) (n : ℕ) :
    (∃ y, EhDizimaPeriodica y ∧ ⌊y⌋ = ⌊x⌋ ∧ ∀ i < n, casas y i = casas x i) ∧
    (∃ y, ¬ EhDizimaPeriodica y ∧ ⌊y⌋ = ⌊x⌋ ∧ ∀ i < n, casas y i = casas x i) := by
  constructor
  · refine ⟨cortaECola x n 0, ?_, cortaECola_concorda x n le_rfl one_pos⟩
    rw [dizima_iff_racional]
    exact ⟨⌊x⌋ + ⌊Int.fract x * 10 ^ n⌋₊ / 10 ^ n, by simp [cortaECola]⟩
  · have h3 := pi_gt_three
    have h4 := pi_lt_four
    refine ⟨cortaECola x n (π - 3), ?_, cortaECola_concorda x n (by linarith) (by linarith)⟩
    rw [dizima_iff_racional]
    rintro ⟨q, hq⟩
    refine irrational_pi ⟨(q - ⌊x⌋) * 10 ^ n - ⌊Int.fract x * 10 ^ n⌋₊ + 3, ?_⟩
    push_cast
    rw [hq, cortaECola]
    field_simp
    ring

/-- Caso particular: para todo `n` existe uma dízima periódica de verdade que coincide com π
em todas as `n` primeiras casas. -/
theorem dizima_que_imita_pi (n : ℕ) :
    ∃ q : ℚ, EhDizimaPeriodica (q : ℝ) ∧ ∀ i < n, casas (q : ℝ) i = casas π i := by
  obtain ⟨⟨y, hy, -, hc⟩, -⟩ := casas_nao_decidem π n
  obtain ⟨q, rfl⟩ := racional_de_dizima hy
  exact ⟨q, hy, hc⟩

end Piracional
