# Piracional

A freaky teory

> **Rascunho:** as provas em Lean deste repositório estão escritas, mas ainda não foram verificadas
> pelo Lean. Este aviso sai quando `lake build` passar.

**A hipótese:** π seria uma dízima periódica, só que com um período tão imenso que ninguém
conseguiria chegar ao ponto em que ele começa a se repetir.

**O resultado:** a hipótese é falsa. π não se repete com período de tamanho nenhum, por maior que
seja. A prova em Lean 4 está neste repositório.

```lean
theorem pi_nunca_repete (N p : ℕ) (hp : 0 < p) :
    ∃ n, N ≤ n ∧ casas π (n + p) ≠ casas π n
```

Em português: escolha qualquer começo `N` e qualquer período `p`, do tamanho que quiser. Sempre
existe uma casa decimal depois de `N` em que a repetição falha.

## O que a intuição acerta

Olhar casas decimais nunca resolve a questão, nem com trilhões delas. Isso também está provado
(`casas_nao_decidem`): para qualquer quantidade `n` de casas conferidas, existe uma dízima
periódica de verdade que coincide com π em todas elas (`dizima_que_imita_pi`).

## Onde ela falha

O passo "então é impossível saber sem ver todos os algarismos" não vale, porque a prova não olha
os algarismos. Ela tem duas partes.

**1. Toda dízima periódica é uma fração.** É o truque da fração geratriz, e funciona para qualquer
tamanho de período. O exemplo 0,123123123... é 41/333 (`exemplo_123`). Um período com um trilhão de
casas daria uma fração enorme, mas ainda uma fração. A recíproca também vale: `dizima_iff_racional`.

**2. π não é fração nenhuma.** Suponha π/2 = a/b, com a e b inteiros do tamanho que você quiser.
Para cada n, considere

$$X_n = \frac{a^{2n+1}}{n!} \int_{-1}^{1} (1 - x^2)^n \cos\left(\frac{\pi x}{2}\right) dx$$

- Se π/2 = a/b, dá para mostrar que X_n é sempre um número inteiro.
- X_n é sempre maior que 0.
- n! cresce mais rápido que a^(2n+1), então, para n grande, X_n fica menor que 1.

Um inteiro entre 0 e 1 não existe, logo π/2 não é a/b. O tamanho de a e b não ajuda: basta tomar
um n maior. É aqui que "imensamente grande" deixa de ser uma saída.

Essa segunda parte é o teorema `irrational_pi` do Mathlib, a biblioteca de matemática do Lean. A
primeira prova de que π é irracional é de Lambert, no século XVIII.

## Os teoremas

| Teorema | O que diz |
| --- | --- |
| `exemplo_123` | 0,123123123... = 41/333 |
| `dizima_iff_racional` | um número é dízima periódica se, e somente se, é uma fração |
| `pi_nao_e_dizima` | π não é dízima periódica |
| `pi_nunca_repete` | para todo começo e todo período, a repetição falha em algum ponto |
| `casas_nao_decidem` | nenhuma quantidade finita de casas decide se um número é dízima |
| `dizima_que_imita_pi` | para todo n, existe uma dízima com as mesmas n primeiras casas de π |

As casas decimais são as do próprio Mathlib (`Real.digits`). "Terminar em zeros" conta como dízima
de período 1, então 0,5 = 0,5000... também entra.

## Experimento numérico

`experimento/periodo_minimo.py` mostra o que dá para concluir só com contas: se π fosse uma dízima,
qual seria o tamanho mínimo do começo somado ao período?

| Casas de π usadas | Começo + período teria pelo menos |
| --- | --- |
| 1.000 | 501 casas |
| 10.000 | 5.001 casas |
| 100.000 | 50.000 casas |

O mínimo cresce para sempre, mas contas assim nunca chegam a "impossível". Quem fecha a questão é a
prova.

## Como conferir

Com o [Lean](https://lean-lang.org/install/) instalado:

```bash
lake exe cache get
```

```bash
lake build
```

Se `lake build` terminar sem erros, o Lean verificou todas as provas.

```bash
python3 experimento/periodo_minimo.py 10000
```
