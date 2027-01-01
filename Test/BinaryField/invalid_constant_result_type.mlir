// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.constant: Expected result to have BinaryFieldType, but found i8 instead
"builtin.module"() ({
  %0 = "binary_field.constant"() <{"value" = 1 : i8}> : () -> i8
}) : () -> ()
