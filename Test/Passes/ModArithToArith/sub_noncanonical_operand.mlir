// RUN: CTREE
// RUN: %if ctree %{ veir-opt %s --print-op-generic -p='mod-arith-to-arith,coerce-mod-arith-function-boundaries,reconcile-cast,canonicalize' | veir-interpret --ctree | filecheck %s --check-prefix=LOWERED %}
// RUN: %if ctree %{ veir-opt %s --print-op-generic -p='mod-arith-to-arith{pow2-width},coerce-mod-arith-function-boundaries{pow2-width},reconcile-cast,canonicalize' | veir-interpret --ctree | filecheck %s --check-prefix=POW2 %}

// The lowering of mod_arith.sub computes (a + q) - b in the intermediate type. Its value is the
// value of mod_arith.sub if b <= a + q, and every subtrahend below the modulus q meets this
// condition. For a subtrahend above a + q the difference wraps around, and this test records the
// values.
// The verifier does not compare a func.call with the type of the function that it calls. The
// function main passes the i8 value 255 to a parameter of type !mod_arith.int<251 : i8>.
// The first run interprets the mod_arith program: (0 - 255) mod 251 = 247.
// The second run interprets its lowering: (0 + 251) - 255 wraps around to 508 in i9, and
// 508 mod 251 = 6. With pow2-width it wraps around to 65532 in i16, and 65532 mod 251 = 21.
// The runs use veir-interpret --ctree, because only the CTree interpreter runs func.call.
// The canonicalize pass folds 0 + 251 in the lowering, which shortens the CTree runs. All three
// runs execute only when lit is given the ctree parameter, as in lit -Dctree=1.

"builtin.module"() ({
  "func.func"() <{sym_name = "neg", function_type = (!mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>}> ({
  ^bb0(%b : !mod_arith.int<251 : i8>):
    %zero = "mod_arith.constant"() <{"value" = 0 : i8}> : () -> !mod_arith.int<251 : i8>
    %r = "mod_arith.sub"(%zero, %b) : (!mod_arith.int<251 : i8>, !mod_arith.int<251 : i8>) -> !mod_arith.int<251 : i8>
    "func.return"(%r) : (!mod_arith.int<251 : i8>) -> ()
  }) : () -> ()
  "func.func"() <{sym_name = "main", function_type = () -> i8}> ({
    %wide = "arith.constant"() <{"value" = 255 : i8}> : () -> i8
    %r = "func.call"(%wide) <{callee = @neg}> : (i8) -> i8
    "func.return"(%r) : (i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK:   Program output: #[0xf7#8]
// LOWERED: Program output: #[0x06#8]
// POW2:    Program output: #[0x15#8]
