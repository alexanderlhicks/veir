// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: sed -e 's/pow/square/' -e 's/ <{"exponent" = 3 : ui64}>//' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=SQUARE
// RUN: sed -e 's/pow/inv/' -e 's/ <{"exponent" = 3 : ui64}>//' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=INV

// binary_field.pow, binary_field.square and binary_field.inv share this verifier. The second and
// third runs drop the exponent and rename pow to square and to inv.
// CHECK: Error verifying input program: binary_field.pow: Expected 0 successor(s)
// SQUARE: Error verifying input program: binary_field.square: Expected 0 successor(s)
// INV: Error verifying input program: binary_field.inv: Expected 0 successor(s)
"builtin.module"() ({
  "func.func"() <{sym_name = "test", function_type = (!binary_field.elem<8, 0x1b>) -> ()}> ({
  ^entry(%a : !binary_field.elem<8, 0x1b>):
    %0 = "binary_field.pow"(%a) [^exit] <{"exponent" = 3 : ui64}> : (!binary_field.elem<8, 0x1b>) -> !binary_field.elem<8, 0x1b>
  ^exit():
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()
