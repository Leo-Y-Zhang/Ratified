/* Print what drat-trim makes of a formula and a proof, for tools/readers.py.

     cc -O2 -DDRAT_TRIM='"<path>/drat-trim.c"' -o reading tools/drat_trim_reading.c
     ./reading <formula.cnf> <proof.drat>

   The reading is done by drat-trim's own parse(). Where that gives up it ends the
   process, so a run without the two last lines means "no reading". */
#include <sys/resource.h>
#define main drat_trim_main
#include DRAT_TRIM
#undef main

static void show (const int *clause) {
  while (*clause) printf ("%i ", *clause++);
  printf ("0 "); }

int main (int argc, char **argv) {
  static struct solver S;
  /* A literal like 2147483647 makes parse() ask for more memory than there is. */
  struct rlimit limit = { 1L << 31, 1L << 31 };
  int i, c;

  if (argc != 3 || setrlimit (RLIMIT_AS, &limit)) return 2;
  S.mode      = FORWARD_UNSAT; /* the backward mode forgets deletions of units */
  S.delete    = 1;
  S.inputFile = fopen (argv[1], "r");
  S.proofFile = fopen (argv[2], "r");
  if (!S.inputFile || !S.proofFile) return 2;

  /* drat-trim's main() guesses from the first twelve bytes whether a proof is
     binary, and takes one that is shorter than two bytes for binary as well. */
  for (i = 0; i < 12 && !S.binMode; i++) {
    c = getc (S.proofFile);
    if (c == EOF) { S.binMode = i < 2; break; }
    S.binMode = binChar (c); }
  rewind (S.proofFile);

  parse (&S);
  printf ("\nformula ");
  for (i = 0; i < S.count - 1 - S.nLemmas; i++) show (S.DB + (S.formula[i] >> INFOBITS));
  printf ("\nproof ");
  for (i = 0; i < S.nStep; i++) {
    printf (S.proof[i] & 1 ? "d " : "a ");
    show (S.DB + (S.proof[i] >> INFOBITS)); }
  printf ("\n");
  return 0; }
