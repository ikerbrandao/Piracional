"""Se π fosse uma dízima periódica, qual seria o tamanho mínimo de começo + período?

Uso: python3 experimento/periodo_minimo.py [casas]      (padrão: 20000)

Isto NÃO prova que π não é dízima (quem prova é o Lean, em Piracional/Pi.lean).
Só mostra o que dá para concluir olhando um número finito de casas:

1. Calcula π com D casas, só com inteiros (fórmula de Machin).
2. Entre todas as frações que têm essas mesmas D casas, acha a de menor denominador q.
   Se π fosse uma fração, o denominador dela seria pelo menos q.
3. Uma dízima com começo N e período p tem denominador que divide 10^N * (10^p - 1),
   que é menor que 10^(N+p). Logo N + p >= (número de algarismos de q).
"""
import sys


def arctan_inv(k: int, um: int) -> int:
    """arctan(1/k) * um, truncado."""
    termo = soma = um // k
    k2, n, sinal = k * k, 3, -1
    while termo:
        termo //= k2
        soma += sinal * (termo // n)
        sinal, n = -sinal, n + 2
    return soma


def pi_truncado(casas: int) -> int:
    """floor(π * 10^casas)."""
    guarda = 20
    um = 10 ** (casas + guarda)
    x = 4 * (4 * arctan_inv(5, um) - arctan_inv(239, um))
    resto = x % 10**guarda
    # o erro do cálculo é bem menor que 10^10 unidades da última casa de guarda
    assert 10**10 < resto < 10**guarda - 10**10, "aumente as casas de guarda"
    return x // 10**guarda


def menor_denominador(a: int, b: int, c: int, d: int) -> int:
    """Menor denominador entre as frações do intervalo fechado [a/b, c/d]."""
    q0, q1 = 1, 0  # denominadores dos convergentes anteriores
    while True:
        k, r = divmod(a, b)
        if r == 0:
            return k * q1 + q0
        if k < c // d:
            return (k + 1) * q1 + q0
        q0, q1 = q1, k * q1 + q0
        # subtrai k e inverte: o intervalo troca de lado
        a, b, c, d = d, c - k * d, b, r


def main() -> None:
    casas = int(sys.argv[1]) if len(sys.argv) > 1 else 20_000
    p = pi_truncado(casas)
    um = 10**casas
    q = menor_denominador(p, um, p + 1, um)
    # conta os algarismos de q sem converter para texto
    n = int((q.bit_length() - 1) * 0.30102999566398)
    while 10**n <= q:
        n += 1
    print(f"casas de π usadas: {casas}")
    print(f"se π = a/b, então b tem pelo menos {n} algarismos")
    print(f"se π fosse dízima, começo + período >= {n} casas")


if __name__ == "__main__":
    main()
