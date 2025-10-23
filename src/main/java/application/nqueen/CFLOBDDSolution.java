package application.nqueen;

import org.ants.cflobdd.CFLOBDD;

public class CFLOBDDSolution {
    private static CFLOBDD[][] vars;
    private static CFLOBDD[][] notVars;
    private static int level;

    private static void declareVariables(int n) throws Throwable {
        vars = new CFLOBDD[n][n];
        notVars = new CFLOBDD[n][n];
        // number of vars needed: n * n
        // level: ceil(log_2(n * n))
        // compute ceil_log_2 without calling Math.log
        level = 0;
        int n2 = n * n;
        while (n2 > 0) {
            n2 >>= 1;
            level++;
        }
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                CFLOBDD var = CFLOBDD.createVar(i * n + j, level);
                vars[i][j] = var; // ownership transfer into array
                notVars[i][j] = CFLOBDD.not(var);
            }
        }
    }

    private static void build(int i, int j, int n, CFLOBDD[][] impBatch) throws Throwable {
        CFLOBDD a = CFLOBDD.createTrue(level);
        CFLOBDD b = CFLOBDD.createTrue(level);
        CFLOBDD c = CFLOBDD.createTrue(level);
        CFLOBDD d = CFLOBDD.createTrue(level);

        int k, l;

        /* No one in the same column */
        for (l = 0; l < n; l++) {
            if (l != j) {
                CFLOBDD mp = CFLOBDD.imp(vars[i][j], notVars[i][l]);
                a.andWith(mp);
                mp.deref();
            }
        }

        /* No one in the same row */
        for (k = 0; k < n; k++) {
            if (k != i) {
                CFLOBDD mp = CFLOBDD.imp(vars[i][j], notVars[k][j]);
                b.andWith(mp);
                mp.deref();
            }
        }

        /* No one in the same up-right diagonal */
        for (k = 0; k < n; k++) {
            int ll = k - i + j;
            if (ll >= 0 && ll < n) {
                if (k != i) {
                    CFLOBDD mp = CFLOBDD.imp(vars[i][j], notVars[k][ll]);
                    c.andWith(mp);
                    mp.deref();
                }
            }
        }

        /* No one in the same down-right diagonal */
        for (k = 0; k < n; k++) {
            int ll = i + j - k;
            if (ll >= 0 && ll < n) {
                if (k != i) {
                    CFLOBDD mp = CFLOBDD.imp(vars[i][j], notVars[k][ll]);
                    d.andWith(mp);
                    mp.deref();
                }
            }
        }
        c.andWith(d);
        b.andWith(c);
        // c.deref();
        a.andWith(b);
        d.deref();
        // b.deref();
        impBatch[i][j] = a;
    }

    public static String Solution(int n) throws Throwable {
        double startTime = System.currentTimeMillis();

        declareVariables(n);

        CFLOBDD[] orBatch = new CFLOBDD[n];
        CFLOBDD[][] impBatch = new CFLOBDD[n][n];

        for (int i = 0; i < n; i++) {
            CFLOBDD condition = CFLOBDD.createFalse(level);
            for (int j = 0; j < n; j++) {
                condition.orWith(vars[i][j]);
            }
            orBatch[i] = condition; // transfer ownership to orBatch
        }

        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                build(i, j, n, impBatch);
            }
        }

        CFLOBDD queen = CFLOBDD.createTrue(level);

        for (int i = 0; i < n; i++) {
            queen.andWith(orBatch[i]);
            orBatch[i].deref();
        }

        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                queen.andWith(impBatch[i][j]);
                impBatch[i][j].deref();
            }
        }

        double endTime = System.currentTimeMillis();return "\t" + String.format("" + (endTime - startTime) / 1000, ".3f") + "\t" + queen.satCount();
    }

    public static void main(String[] args) throws Throwable {
        // Solution(1);
        // Solution(2);
        // Solution(3);
        // Solution(4);
        // Solution(5);
        // Solution(6);
        System.out.println(Solution(10));
    }
}
