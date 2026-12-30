# The Budge theorem prover

Budge-TP is a computer program that allows expressing formal systems and deriving theorems.

Try online: https://budge.space.fast/

## Syntax

Every statement in a Budge-TP code is of the form:

```
r<name> : <expr> [-> <expr> -> ... -> <expr>]
t<name> : <ruleN> [x=X;y=Y;...] [arg1] [arg2] [...] [argn]
p<name> : <text>
<?py
<python code>
?>
<?py <python code> ?>
```

A `<name>` is any string of characters except `:`, `#` and whitespace (and `;`, for a theorem named in a substitution). An `<expr>` may contain `:` and spaces, as in `x:s` or `|- Mx`; it cannot contain `->`, which separates a rule's expressions, or `#`, which starts a comment anywhere on a line. Square brackets represent optional values.

Lowercase characters in a rule expression are considered a variable and will be used for substitution within the expressions.

Prose statements (`p<name>`) print their text prefixed with `-- `, interleaved with theorem results in source order. The prefix distinguishes prose from derived theorems (which always use `name : value` form) so prose cannot spoof a theorem result. Prose supports `!` suppression like theorems.

Python blocks are meta-programs: lines between `<?py` and `?>` (each on its own line), or the code in a one-line `<?py ... ?>`, are Python code, run with `__file__` (the Budge file), `env` (everything read and checked so far) and `load(path)` defined. Whatever the block prints is Budge code: it takes the block's place and is checked like any other code, so a wrong step is still rejected. `load` reads another Budge file, with the path relative to the current one: it is fully checked, its rules and theorems become available under the same names (a name clash is an error), it is loaded only once even if loaded several times, and its theorems and prose are not printed. Cycles are errors. This is how files use each other: `<?py load('lib/logic.btp') ?>`. Budge-TP itself provides nothing else; proof-building helpers are ordinary Python libraries, such as [`examples/lib/tactics.py`](./examples/lib/tactics.py) for the example library (natural deduction, equation chains, induction, quantifier instantiation). `--expand DIR` writes every loaded file with its blocks replaced by their output (keeping the `load` lines), and `--pure` checks a file without running any Python: it reads `<?py load('file') ?>` itself and rejects every other block. So a proof's expansion, checked with `--pure`, depends on nothing but the checker and the rules.

```
python3 budge-tp.py examples/primes.btp
python3 budge-tp.py --expand out examples/primes.btp && python3 budge-tp.py --pure out/primes.btp
cd examples && python3 ../budge-tp.py < miu.btp   # no file (or -): stdin; load() paths from the current directory
python3 lint.py examples/*.btp examples/lib/*.btp   # advice: rules never applied, hidden theorems never used
```

[`translators/`](./translators/README.md) turns Metamath databases and Prolog programs into Budge-TP files for the checker.

## Semantics

The syntax `r<name>` specifies a rule, and `t<name>` specifies a theorem.

In a rule, all expressions but the last are considered the hypothesis (arguments to be passed when used in a theorem), and the last is the conclusion.

For theorems, the rule `<ruleN>` will be applied to the corresponding arguments. Substitution with theorems (`x` with theorem `X`; `y` with theorem `Y`...) will be performed in both the rule's hypotheses and the theorem's provided argument, and they will be matched/unified. If unification is successful, the final argument in the rule `argn` will be the result.

Budge-TP will print all derived theorems except those whose name ends in a `!`.

## Library

[`examples/lib`](./examples/lib) holds reusable theories:

- [logic.btp](./examples/lib/logic.btp) - Classical propositional logic in Hilbert's system (axioms K, S, contraposition, ∧, ∨, modus ponens), deriving identity, hypothetical syllogism, double negation elimination and introduction, contraposition, ex falso, disjunctive syllogism and commutativity of ∧ and ∨
- [fol.btp](./examples/lib/fol.btp) - First-order logic with equality: ∀ and ∃ with de Bruijn indices (capture-free instantiation, generalisation, ∃-elimination) and the equality axioms
- [peano.btp](./examples/lib/peano.btp) - The defining equations of + and ·, congruence, and induction
- [boolean.btp](./examples/lib/boolean.btp) - Boolean algebra (Huntington's axioms) over the terms of fol.btp
- [field.btp](./examples/lib/field.btp) - The field axioms: +, ·, negation and reciprocal
- [list.btp](./examples/lib/list.btp) - Lists of numbers, with list relations: append, car/cdr, membership, sum, max, substitution, reversal, sortedness
- [strings.btp](./examples/lib/strings.btp) - String concatenation and sequences, and GEB's hyphen strings
- [tally.btp](./examples/lib/tally.btp) - Tally numbers (||| is 3) with order, and multiplication and powers modulo n
- [semiring.btp](./examples/lib/semiring.btp) - Commutativity, associativity and distributivity of + and ·, each proved by induction
- [nd.btp](./examples/lib/nd.btp) - Natural deduction as derived Hilbert schemas: currying, permutation, contraction, contraposition, reductio, excluded middle
- [order.btp](./examples/lib/order.btp) - ≤ and < as formulas: totality, cancellation, and their interaction with successor
- [divides.btp](./examples/lib/divides.btp) - Divisibility: transitivity, products, sums, cancellation, and a common divisor of a and a+1 is 1
- [fact.btp](./examples/lib/fact.btp) - Factorial: n! ≥ 1, and every 1 ≤ d ≤ n divides n!
- [sum.btp](./examples/lib/sum.btp) - SUM(n) = 0 + 1 + ... + n, defined by recursion
- [parity.btp](./examples/lib/parity.btp) - n mod 2 and n div 2 defined by recursion, with lemmas about them
- [hoare.btp](./examples/lib/hoare.btp) - Hoare logic: assignment, sequence, skip, if, while and consequence rules over a small imperative language

## Example

In the `examples` folder you can find the following proofs:

- [Gestalt](./examples/gestalt.btp) - Differentiation and contact in Gestalt therapy
- [Gauss](./examples/gauss.btp) - Gauss's sum formula 0 + 1 + ... + n = n(n+1)/2 from Peano's axioms, using the library
- [God](./examples/God.btp) - Anselm's ontological argument as a contraposition, using the library
- [Aquinas](./examples/aquinas.btp) - Aquinas's First Way: no infinite regress of movers gives an unmoved mover, and makes "moved by another" redundant
- [Automaton](./examples/automaton.btp) - A finite-state machine
- [Binary search](./examples/bsearch.btp) - Integer square root by binary search, verified with Hoare logic (the midpoint lies strictly between the ends), extracted to [bsearch.py](./examples/bsearch.py)
- [Boolean](./examples/boolean.btp) - An identity of Boolean algebra, proved for an arbitrary element, generalised and instantiated
- [Budge system (two-register)](./examples/budge-pl.btp) - Based on my [Budge programming language](https://github.com/bor0/budge/tree/main/pl)
- [CL](./examples/cl.btp) - Propositional logic with ∧ and ∨ by hand, using the library
- [Compiler](./examples/compiler.btp) - A verified compiler: arithmetic expressions compiled to a stack machine compute their value, for every expression (McCarthy–Painter)
- [Coordgame](./examples/coordgame.btp) - Game on coordinates implementation
- [Division](./examples/division.btp) - Division with remainder: ∀b ≠ 0 ∀a ∃q ∃r. a = b·q + r ∧ r < b
- [DND](./examples/dnd.btp) - Prime numbers (divisibility)
- [Factoring](./examples/factoring.btp) - ax + by + cxy + d = 0 rewritten as (a + cy)(cx + b) = ab - cd by division with remainder, from the field axioms
- [GCD](./examples/gcd.btp) - Euclid's algorithm verified with Hoare logic: the result is the greatest common divisor, extracted to [gcd.py](./examples/gcd.py)
- [Hanoi](./examples/hanoi.btp) - An implementation of the rules for Hanoi's tower
- [Hoare logic](./examples/hoare.btp) - A program counting odd numbers, verified from Peano's axioms with Hoare logic, extracted to [hoare.py](./examples/hoare.py)
- [List](./examples/list.btp) - List implementation and some example functions on them
- [LLM](./examples/llm.btp) - A toy bigram language model with greedy decoding
- [MU puzzle](./examples/miu.btp) - A simple usage of a small formal system
- [Parity](./examples/parity.btp) - Every number is even or odd: ∀n ∃k. n = k+k ∨ n = k+k+1
- [Peano's axioms](./examples/peano.btp) - Computation, ∀-instantiation and generalisation by hand, using the library
- [PQ](./examples/pq.btp) - Number addition
- [Run-Length Encoder decompressor](./examples/rle.btp) - Based on lists, an encoding/decoding algorithm
- [Quantifiers](./examples/quantifiers.btp) - First-order reasoning with ∀ and ∃ by hand, using the library
- [Primes](./examples/primes.btp) - Euclid: there are infinitely many primes, from Peano's axioms
- [Stack machine](./examples/stack.btp) - Forth-style programs proved equivalent by symbolic execution: SWAP SWAP and ROT ROT ROT do nothing, and ADD DUP MUL computes the same as DUP ROT DUP ROT ADD ROT ROT SWAP ADD MUL
- [RSA](./examples/rsa.btp) - Toy RSA encryption and decryption using tally numbers
- [SKI calculus](./examples/ski.btp) - SKI calculus
- [TQ](./examples/tq.btp) - Number multiplication
- [Two stacks](./examples/twostack.btp) - Two stacks make a Turing machine's tape: the 2-state busy beaver halts with four 1s
- [Typed](./examples/typed.btp) - Shows the distinction between terms and theorems
- [Whirlpool](./examples/whirlpool.btp) - The self-referential trap of searching for escape, and cognitive defusion
