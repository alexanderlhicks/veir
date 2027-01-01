// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.constant: Expected result to have BinaryFieldType of positive degree, but found !binary_field.elem<0, 0x0> instead
"builtin.module"() ({
  %0 = "binary_field.constant"() <{"value" = 0 : i0}> : () -> !binary_field.elem<0, 0>
}) : () -> ()
