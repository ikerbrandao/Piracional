<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figuras/capa-escuro.svg">
  <img src="figuras/capa-claro.svg" width="100%" alt="Piracional. E se π se repetisse, só que longe demais para alguém ver? Ao lado, a letra π desenhada com as próprias casas decimais de π.">
</picture>

*a freaky theory*

</div>

## O devaneio

Todo mundo diz que π é irracional: infinitas casas decimais, sem repetição. Um dia me veio uma
dúvida:

> E se π for uma dízima periódica, como 0,123123123..., só que com um período imensamente grande?
> Tão grande que ninguém nunca chegaria ao ponto em que ele começa a se repetir. Como alguém pode
> garantir que não é isso sem ver todos os algarismos?

Em vez de aceitar um "porque sim", resolvi testar a ideia com matemática e com
[Lean](https://lean-lang.org), uma linguagem em que o computador confere cada passo de uma prova.

**Resposta curta:** a hipótese está errada. π não se repete, com período de tamanho nenhum. Mas uma
parte do devaneio está certa, e é ela que deixa a pergunta interessante.

## O que eu acertei: olhar não basta

Cada quadradinho abaixo é uma casa decimal; a cor diz qual algarismo está ali.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figuras/tecido-escuro.svg">
  <img src="figuras/tecido-claro.svg" width="100%" alt="Três tecidos de 441 casas decimais. O de 1/43 tem listras verticais, porque repete a cada 21 casas. O da impostora, que repete a cada 441 casas, e o de π são idênticos e parecem ruído.">
</picture>

Em 1/43 a repetição salta aos olhos: viram listras. Já a impostora é uma dízima de verdade, uma
fração, montada para copiar as 441 primeiras casas de π e só então recomeçar. Nesse trecho ela é
**idêntica** a π.

E dá para fazer uma impostora para qualquer quantidade de casas: mil, um trilhão, o que você quiser.
Então conferir algarismos, por mais que sejam, **nunca** vai provar que π não se repete. Até aqui, a
minha intuição estava certa.

## Onde eu errei: a prova não precisa olhar

O escorregão foi este passo:

> ~~Não dá para ver todos os algarismos, logo não dá para saber.~~

Ver os algarismos é *um* jeito de saber, não o único. Ninguém testou todos os números para concluir
que a soma de dois pares é sempre par. Com π é parecido, em dois passos.

### 1. Se repete, é fração

Seja x = 0,123123123... Então 1000x = 123,123123... Subtraindo um do outro, a parte infinita some:

$$1000x - x = 123 \quad\Rightarrow\quad x = \frac{123}{999} = \frac{41}{333}$$

O truque funciona para qualquer período. Se ele tiver um trilhão de casas, multiplique por 10
elevado a um trilhão. A fração sai monstruosa, mas sai. Por isso a minha hipótese equivale a dizer:

> π é uma fração, talvez com números gigantescos.

### 2. π não é fração, nem gigantesca

Suponha que fosse: π/2 = a/b, com a e b inteiros do tamanho que você quiser. Para cada n, monte
este número:

$$X_n = \frac{a^{2n+1}}{n!} \int_{-1}^{1} (1 - x^2)^n \cos\left(\frac{\pi x}{2}\right) dx$$

Ele é escolhido a dedo, porque três coisas acontecem ao mesmo tempo:

- **Se π/2 = a/b, todo Xₙ é um número inteiro.** Essa é a parte trabalhosa da prova.
- **Todo Xₙ é maior que zero.**
- **Xₙ acaba ficando menor que 1.** O n! no denominador sempre vence a potência de a.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="figuras/queda-escuro.svg">
  <img src="figuras/queda-claro.svg" width="100%" alt="Gráfico de X_n supondo π = 22/7. Ele sobe até cerca de 10 elevado a 51 em n = 120 e depois cai, ficando abaixo de 1 em n = 326, na faixa onde não existe nenhum inteiro.">
</picture>

Só que não existe inteiro entre 0 e 1. A suposição quebra, e π/2 não é a/b.

### E se a fração for imensa?

Era a minha saída de emergência, e é aqui que ela se fecha. Aumentar a fração só adia a queda:

| Se π fosse uma fração com π/2 = a/b e | Xₙ cairia abaixo de 1 em |
| --- | --- |
| a = 11 (o caso de 22/7) | n = 326 |
| a = 355 (o caso de 355/113) | n = 342.565 |
| a = 1.000.000 | n perto de 2,718 trilhões |
| a qualquer | n perto de *e* · a² |

A contradição sempre chega, porque o n também pode ser tão grande quanto for preciso. A prova não
testa uma fração por vez: ela elimina todas de uma só vez. E o número que aparece ali na última
linha é o *e* = 2,71828..., outro irracional famoso.

## O juiz: Lean

Não precisa acreditar em mim, nem em "todo mundo diz". O teorema central deste repositório é:

```lean
theorem pi_nunca_repete (N p : ℕ) (hp : 0 < p) :
    ∃ n, N ≤ n ∧ casas π (n + p) ≠ casas π n
```

Em português: escolha o começo `N` e o período `p` que quiser, do tamanho que quiser. Sempre existe
uma casa decimal, depois de `N`, em que a repetição falha.

**O Lean 4 aceitou todas as provas daqui.** Nenhuma usa `sorry`, o comando que deixa um passo em
aberto, e todas se apoiam só nos três axiomas padrão do Lean (`propext`, `Classical.choice` e
`Quot.sound`).

<details>
<summary><b>Todos os teoremas</b></summary>

<br>

| Teorema | O que diz |
| --- | --- |
| `exemplo_123` | 0,123123123... = 41/333 |
| `dizima_iff_racional` | um número é dízima periódica se, e somente se, é uma fração |
| `pi_nao_e_dizima` | π não é dízima periódica |
| `pi_nunca_repete` | para todo começo e todo período, a repetição falha em algum ponto |
| `casas_nao_decidem` | nenhuma quantidade finita de casas decide se um número é dízima |
| `dizima_que_imita_pi` | para todo n, existe uma dízima com as mesmas n primeiras casas de π |

Os quatro primeiros mostram onde eu errei; os dois últimos, o que eu acertei. As provas estão em
[`Piracional/Dizima.lean`](Piracional/Dizima.lean) e [`Piracional/Pi.lean`](Piracional/Pi.lean).

A irracionalidade de π em si (o passo 2) é o teorema `irrational_pi` do Mathlib, a biblioteca de
matemática do Lean. As casas decimais também são as do Mathlib (`Real.digits`). Terminar em zeros
conta como repetir com período 1, então 0,5 = 0,5000... também é dízima aqui.

</details>

<details>
<summary><b>Até onde dá para ir só com contas</b></summary>

<br>

`experimento/periodo_minimo.py` calcula π e responde: se ele fosse uma dízima, qual seria o tamanho
mínimo do começo somado ao período?

| Casas de π usadas | Começo + período teria pelo menos |
| --- | --- |
| 1.000 | 501 casas |
| 10.000 | 5.001 casas |
| 100.000 | 50.000 casas |

O mínimo cresce sem parar, mas nunca vira "impossível". É a minha intuição em forma de tabela: conta
nenhuma fecha a questão. A prova fecha.

</details>

<details>
<summary><b>Conferir no seu computador</b></summary>

<br>

Com o [Lean instalado](https://lean-lang.org/install/):

```bash
lake exe cache get
```

```bash
lake build
```

Se terminar sem erros, o Lean aceitou todas as provas. O experimento e as figuras só precisam de
Python 3:

```bash
python3 experimento/periodo_minimo.py 10000
```

```bash
python3 figuras/gerar.py
```

</details>

## Valeu a pena questionar um "fato"?

Valeu. "Todo mundo diz" não é argumento, e π ser irracional nem sempre foi um fato: foi uma suspeita
até Johann Lambert conseguir uma prova, no século XVIII. "Como você sabe?" é justamente a pergunta
que uma prova responde.

A diferença entre um fato matemático e uma opinião popular é que o fato aguenta a pergunta. Este
aguentou, e agora eu sei *por que* π não se repete, em vez de só ter ouvido dizer.

E ainda sobra devaneio. Destas, até hoje, ninguém sabe a resposta:

- Todo algarismo de 0 a 9 aparece infinitas vezes em π?
- π + *e* é irracional?
