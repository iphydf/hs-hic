typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->head;
    table->head = entry;
    return true;
}

static Entry *_Nullable table_take(Table *_Nonnull table)
{
    Entry *entry = table->head;
    if (entry != nullptr) {
        table->head = entry->next;
    }
    return entry;
}

void table_clear(Table *_Nonnull table)
{
    Entry *entry = table_take(table);
    while (entry != nullptr) {
        free(entry->data);
        free(entry);
        entry = table_take(table);
    }
}

bool table_remove_first(Table *_Nonnull table)
{
    if (table->head == nullptr) {
        return false;
    }
    Entry *next = table->head->next;
    free(table->head->data);
    free(table->head);
    table->head = next;
    return true;
}
