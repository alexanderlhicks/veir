// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.constant: Expected 1 result(s)
"builtin.module"() ({
  "binary_field.constant"() <{"value" = 1 : i8}> : () -> ()
}) : () -> ()
