int main(int len, double* x, double* y) {
    double s = 0.;
    for (int i = 0; i < len; i++) y[i] += x[i]*x[i];
    return s;
}
