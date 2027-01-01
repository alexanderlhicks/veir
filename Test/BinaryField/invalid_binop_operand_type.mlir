// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: sed 's/add/mul/' %s > %t && not veir-opt %t 2>&1 | filecheck %s --check-prefix=MUL

// binary_field.add and binary_field.mul share this verifier. The second run renames add to mul.
// CHECK: Error verifying input program: binary_field.add: Expected operands to have BinaryFieldType, but found i8 instead
// MUL: Error verifying input program: binary_field.mul: Expected operands to have BinaryFieldType, but found i8 instead
"builtin.module"() ({
  %a = "arith.constant"() <{value = 1 : i8}> : () -> i8
  %0 = "binary_field.add"(%a, %a) : (i8, i8) -> i8
}) : () -> ()
