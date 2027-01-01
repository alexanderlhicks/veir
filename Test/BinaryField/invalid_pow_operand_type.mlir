// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.pow: Expected operand to have BinaryFieldType, but found i8 instead
"builtin.module"() ({
  %a = "arith.constant"() <{value = 1 : i8}> : () -> i8
  %0 = "binary_field.pow"(%a) <{"exponent" = 3 : ui64}> : (i8) -> i8
}) : () -> ()
