package certikotlin.auto;

import java.math.BigInteger;
import java.util.List;

/**
 * Finds the combination of facts that refutes them. For facts {@code l <= r} it looks for multipliers {@code m >= 0}
 * such that in the sum of the {@code m * (l - r)} no variable has a negative coefficient and the constant is positive:
 * since variables are natural numbers, the sum of the facts is then absurd (Farkas' lemma).
 *
 * <p>Exact rational simplex, phase one, with Bland's rule. Nothing here is trusted: Arend checks the multipliers.
 */
final class Simplex {
  private Simplex() {}

  private record Q(BigInteger n, BigInteger d) {
    static final Q ZERO = new Q(BigInteger.ZERO, BigInteger.ONE);
    static final Q ONE = new Q(BigInteger.ONE, BigInteger.ONE);

    static Q of(BigInteger n) { return new Q(n, BigInteger.ONE); }

    static Q make(BigInteger n, BigInteger d) {
      if (n.signum() == 0) return ZERO;
      BigInteger g = n.gcd(d);
      if (d.signum() < 0) g = g.negate();
      return new Q(n.divide(g), d.divide(g));
    }

    Q minus(Q o) { return make(n.multiply(o.d).subtract(o.n.multiply(d)), d.multiply(o.d)); }
    Q times(Q o) { return make(n.multiply(o.n), d.multiply(o.d)); }
    Q over(Q o) { return make(n.multiply(o.d), d.multiply(o.n)); }
    int sign() { return n.signum(); }
    int compare(Q o) { return n.multiply(o.d).compareTo(o.n.multiply(d)); }
  }

  /**
   * @param facts for each fact, the coefficients of {@code l - r}: those of the variables, then the constant
   * @return integer multipliers, or null if there are none
   */
  static BigInteger[] refute(List<BigInteger[]> facts, int variables) {
    int n = facts.size();
    int rows = variables + 1;
    // Row j < variables:  sum m_i a_ij - s_j = 0.   Last row:  sum m_i k_i - s = 1.
    // Rows with right side 0 are negated, so that their slack starts in the basis; the last needs an artificial variable.
    int cols = n + rows + 1;
    Q[][] t = new Q[rows][cols + 1];
    int[] basis = new int[rows];
    for (int j = 0; j < rows; j++) {
      boolean last = j == variables;
      for (int i = 0; i < cols + 1; i++) t[j][i] = Q.ZERO;
      for (int i = 0; i < n; i++) t[j][i] = Q.of(last ? facts.get(i)[j] : facts.get(i)[j].negate());
      t[j][n + j] = Q.of(last ? BigInteger.ONE.negate() : BigInteger.ONE);
      if (last) {
        t[j][cols - 1] = Q.ONE;
        t[j][cols] = Q.ONE;
      }
      basis[j] = last ? cols - 1 : n + j;
    }
    // The artificial variable is to become 0. Its row is the objective, as long as it is in the basis.
    while (true) {
      int art = -1;
      for (int j = 0; j < rows; j++) if (basis[j] == cols - 1) art = j;
      if (art < 0 || t[art][cols].sign() == 0) break;
      int enter = -1;
      for (int i = 0; i < cols - 1; i++) if (t[art][i].sign() > 0) { enter = i; break; }
      if (enter < 0) return null;
      int leave = -1;
      Q best = null;
      for (int j = 0; j < rows; j++) {
        if (t[j][enter].sign() <= 0) continue;
        Q ratio = t[j][cols].over(t[j][enter]);
        int c = best == null ? -1 : ratio.compare(best);
        if (c < 0 || c == 0 && basis[j] < basis[leave]) { best = ratio; leave = j; }
      }
      Q p = t[leave][enter];
      for (int i = 0; i <= cols; i++) if (t[leave][i].sign() != 0) t[leave][i] = t[leave][i].over(p);
      for (int j = 0; j < rows; j++) {
        if (j == leave || t[j][enter].sign() == 0) continue;
        Q f = t[j][enter];
        for (int i = 0; i <= cols; i++) if (t[leave][i].sign() != 0) t[j][i] = t[j][i].minus(f.times(t[leave][i]));
      }
      basis[leave] = enter;
    }
    Q[] m = new Q[n];
    for (int i = 0; i < n; i++) m[i] = Q.ZERO;
    BigInteger lcm = BigInteger.ONE;
    for (int j = 0; j < rows; j++) if (basis[j] < n) {
      m[basis[j]] = t[j][cols];
      lcm = lcm.multiply(t[j][cols].d.divide(lcm.gcd(t[j][cols].d)));
    }
    BigInteger[] result = new BigInteger[n];
    for (int i = 0; i < n; i++) result[i] = m[i].n.multiply(lcm.divide(m[i].d));
    return result;
  }
}
