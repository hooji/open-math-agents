"""Generate the Lean file proving "every 2 < n < 301989888 has a smaller Collatz iterate" with the residue sieve.

usage: gen_sieve2.py <library.lean> <import line> <theorem header> <header comment file> > out.lean

Residues modulo 65536 are handled in 8 ranges of 8192.  For each range, from the top one down, one proof checks the
survivors of that range one after another (each survivor: 4096 + 512 packed lanes), extending the list of survivors;
a walk over the 2048 residues = 3 mod 4 of the range checks that every other residue drops within 16 steps.
"""
import sys
lib, imp, header, hdrfile = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
Q, W = 8, 8192

def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def dead(r):
    x = r
    for _ in range(17):
        if x < r: return True
        x = T(x)
    return False

surv = [r for r in range(3, 65536, 4) if not dead(r)]
desc = list(reversed(surv))                       # largest first
J = len(desc)
src = open(lib, encoding="utf-8").read()
body = src.split("\n", 1)[1].split("theorem test_small")[0].rstrip()
out = [imp, "", open(hdrfile, encoding="utf-8").read().rstrip(), body, ""]
out.append("/- The survivors modulo `65536`, largest first: `s t` holds the `t` largest ones in increasing order. -/\n")
out.append("def s0 : List ℕ := []")
for t, r in enumerate(desc):
    out.append(f"def s{t+1} : List ℕ := {r} :: s{t}")
out.append("")
# t_q = number of survivors >= W*q
tq = [sum(1 for r in surv if r >= W * q) for q in range(Q + 1)]      # tq[Q] = 0
for q in range(Q - 1, -1, -1):
    lo, hi = tq[q + 1], tq[q]
    lines = ["set_option maxRecDepth 100000 in", f"theorem blk{q} : AllOK s{hi} := by"]
    lines.append(f"  have a{lo} : AllOK s{lo} := " + ("nil_ok" if q == Q - 1 else f"blk{q+1}"))
    for t in range(lo, hi):
        lines.append(f"  have a{t+1} : AllOK s{t+1} := cons_ok {desc[t]} s{t} a{t} (by decide +kernel)")
    lines.append(f"  exact a{hi}")
    out.append("\n".join(lines) + "\n")
for q in range(Q):
    out.append(f"theorem wk{q} : walk 2048 {W*q+3} s{tq[q]} = true := by decide +kernel")
cases = []
for q in range(Q):
    cases.append(f"""    · exact sieve_part 2048 {W*q+3} s{tq[q]} (by norm_num) wk{q} blk{q} (n % 65536) (n / 65536)
        ((n % 65536 - {W*q+3}) / 4) (by omega) (by omega) (by omega) (by omega)""")
out.append(f"""
theorem all_res (n : ℕ) (h3 : n % 4 = 3) (hN : n < 301989888) : ∃ s, T^[s] n < n := by
  have hn : n % 65536 + 65536 * (n / 65536) = n := Nat.mod_add_div n 65536
  have hq : n % 65536 / 8192 < 8 := by omega
  have key : ∀ q, q < 8 → n % 65536 / 8192 = q →
      ∃ s, T^[s] (n % 65536 + 65536 * (n / 65536)) < n % 65536 + 65536 * (n / 65536) := by
    intro q hq' hqe
    interval_cases q
{chr(10).join(cases)}
  have h := key _ hq rfl
  rw [hn] at h
  exact h

end CV

{header} := by
  intro n h2 hN
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact ⟨1, by rw [Function.iterate_one, CV.step_even he]; omega⟩
  · by_cases h4 : n % 4 = 1
    · obtain ⟨j, hj⟩ := CV.Titer_is_iterate 2 n
      refine ⟨j, ?_⟩
      rw [hj, Function.iterate_succ_apply, Function.iterate_one]
      exact CV.T2_lt n h4 (by omega)
    · obtain ⟨s, hs⟩ := CV.all_res n (by omega) hN
      obtain ⟨j, hj⟩ := CV.Titer_is_iterate s n
      exact ⟨j, by rw [hj]; exact hs⟩""")
print("\n".join(out))
sys.stderr.write("survivors %d, per range (top first): %s, lanes %d\n" % (J, [tq[q] - tq[q + 1] for q in range(Q - 1, -1, -1)], J * 4608))
