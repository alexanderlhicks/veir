// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: sed -e 's/pow/square/' -e 's/ <{"exponent" = 3 : ui64}>//' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=SQUARE
// RUN: sed -e 's/pow/inv/' -e 's/ <{"exponent" = 3 : ui64}>//' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=INV

// binary_field.pow, binary_field.square and binary_field.inv share this verifier. The second and
// third runs drop the exponent and rename pow to square and to inv.
// CHECK: Error verifying input program: binary_field.pow: Expected operand to have BinaryFieldType, but found i8 instead
// SQUARE: Error verifying input program: binary_field.square: Expected operand to have BinaryFieldType, but found i8 instead
// INV: Error verifying input program: binary_field.inv: Expected operand to have BinaryFieldType, but found i8 instead
"builtin.module"() ({
  %a = "arith.constant"() <{value = 1 : i8}> : () -> i8
  %0 = "binary_field.pow"(%a) <{"exponent" = 3 : ui64}> : (i8) -> i8
}) : () -> ()
