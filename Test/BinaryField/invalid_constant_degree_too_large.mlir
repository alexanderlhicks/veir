// RUN: not veir-opt %s 2>&1 | filecheck %s

// The verifier rejects a degree above 16777215, the largest width of an MLIR integer type.
// CHECK: Error verifying input program: binary_field.constant: Expected result to have BinaryFieldType of degree at most 16777215, but found !binary_field.elem<16777216, 0x0> instead
"builtin.module"() ({
  %0 = "binary_field.constant"() <{"value" = 0 : i16777216}> : () -> !binary_field.elem<16777216, 0>
}) : () -> ()
